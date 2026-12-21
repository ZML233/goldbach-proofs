import Mathlib
import Conjectures.Goldbach.PortWangRefinedOccupationAsymptoticUpperPremise
import Conjectures.Goldbach.RoughTripleOccupationPrices
import Conjectures.Goldbach.RoughPaidTripleNetSum.IntegralCert

open scoped BigOperators
open Finset MeasureTheory Set RoughPaidTripleNetSumCert

private lemma singular_series_pos :
    (0 : ℝ) < ∏' p : ℕ, if p.Prime ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1 := by
  let f : ℕ → ℝ := fun p => if p.Prime ∧ 2 < p then 1 / ((p : ℝ) - 1) ^ 2 else 0
  have hf_eq : ∀ p : ℕ, (if p.Prime ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1) = 1 - f p := by
    intro p; dsimp [f]; split_ifs <;> ring
  simp_rw [hf_eq]
  have hf_nn : ∀ p : ℕ, 0 ≤ f p := by
    intro p; dsimp [f]; split_ifs <;> positivity
  have hf_le1 : ∀ p : ℕ, f p ≤ 1 / 4 := by
    intro p; dsimp [f]; split_ifs with h
    · have hp : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast h.2
      have : (4 : ℝ) ≤ ((p : ℝ) - 1) ^ 2 := by nlinarith
      exact one_div_le_one_div_of_le (by norm_num) this
    · norm_num
  have hsum_range : ∀ n : ℕ, ∑ k ∈ Finset.range n, f k ≤ 7 / 12 := by
    have htele : ∀ m : ℕ,
        ∑ k ∈ Finset.Ico 5 (5 + m), (1 / ((k : ℝ) - 1) ^ 2) ≤ 1 / 3 := by
      intro m
      have hstep : ∀ k ∈ Finset.Ico 5 (5 + m),
          1 / ((k : ℝ) - 1) ^ 2 ≤ 1 / ((k : ℝ) - 2) - 1 / ((k : ℝ) - 1) := by
        intro k hk
        have hk5 : (5 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hk).1
        have h1 : 0 < (k : ℝ) - 2 := by linarith
        have h2 : 0 < (k : ℝ) - 1 := by linarith
        have hsub : 1 / ((k : ℝ) - 2) - 1 / ((k : ℝ) - 1) = 1 / (((k : ℝ) - 2) * ((k : ℝ) - 1)) := by
          field_simp; ring
        rw [hsub]
        apply one_div_le_one_div_of_le (mul_pos h1 h2)
        nlinarith
      calc ∑ k ∈ Finset.Ico 5 (5 + m), (1 / ((k : ℝ) - 1) ^ 2)
          ≤ ∑ k ∈ Finset.Ico 5 (5 + m), (1 / ((k : ℝ) - 2) - 1 / ((k : ℝ) - 1)) :=
            Finset.sum_le_sum hstep
        _ = 1 / (3 : ℝ) - 1 / ((3 + m : ℕ) : ℝ) := by
            clear hstep
            induction m with
            | zero => simp
            | succ m ih =>
              rw [show 5 + (m + 1) = (5 + m) + 1 by omega, Finset.sum_Ico_succ_top (by omega)]
              rw [ih]
              have h1 : ((5 + m : ℕ) : ℝ) - 2 = ((3 + m : ℕ) : ℝ) := by push_cast; ring
              have h2 : ((5 + m : ℕ) : ℝ) - 1 = ((3 + (m + 1) : ℕ) : ℝ) := by push_cast; ring
              rw [h1, h2]; ring
        _ ≤ 1 / 3 := by
            have : (0 : ℝ) ≤ 1 / ((3 + m : ℕ) : ℝ) := by positivity
            linarith
    intro n
    have hfilt : ∑ k ∈ Finset.range n, f k =
        ∑ k ∈ (Finset.range n).filter (fun k => k.Prime ∧ 2 < k), f k := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun k _ => ?_
      dsimp [f]; split_ifs <;> rfl
    rw [hfilt]
    have hsub' : (Finset.range n).filter (fun k => k.Prime ∧ 2 < k) ⊆
        {3} ∪ Finset.Ico 5 (5 + n) := by
      intro k hk
      obtain ⟨hkn, hp, h2k⟩ := Finset.mem_filter.mp hk
      have hkn' := Finset.mem_range.mp hkn
      by_cases hk3 : k = 3
      · simp [hk3]
      · have hk4 : k ≠ 4 := fun h => by subst h; norm_num at hp
        exact Finset.mem_union_right _ (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
    calc ∑ k ∈ (Finset.range n).filter (fun k => k.Prime ∧ 2 < k), f k
        ≤ ∑ k ∈ ({3} ∪ Finset.Ico 5 (5 + n)), f k :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub' (fun k _ _ => hf_nn k)
      _ ≤ f 3 + ∑ k ∈ Finset.Ico 5 (5 + n), f k := by
          rw [Finset.sum_union (by simp)]
          simp
      _ ≤ 1 / 4 + ∑ k ∈ Finset.Ico 5 (5 + n), (1 / ((k : ℝ) - 1) ^ 2) := by
          have h3 : f 3 ≤ 1 / 4 := hf_le1 3
          have hs : ∑ k ∈ Finset.Ico 5 (5 + n), f k ≤
              ∑ k ∈ Finset.Ico 5 (5 + n), (1 / ((k : ℝ) - 1) ^ 2) := by
            refine Finset.sum_le_sum fun k hk => ?_
            dsimp [f]; split_ifs
            · exact le_rfl
            · positivity
          linarith
      _ ≤ 1 / 4 + 1 / 3 := by linarith [htele n]
      _ = 7 / 12 := by norm_num
  have hprod_lb : ∀ s : Finset ℕ, 1 - ∑ k ∈ s, f k ≤ ∏ k ∈ s, (1 - f k) := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.prod_insert ha]
      have hfa : 0 ≤ f a := hf_nn a
      have hfa1 : 0 ≤ 1 - f a := by linarith [hf_le1 a]
      have hsum_nn : 0 ≤ ∑ k ∈ s, f k := Finset.sum_nonneg (fun k _ => hf_nn k)
      have h1 : (1 - f a) * (1 - ∑ k ∈ s, f k) ≤ (1 - f a) * ∏ k ∈ s, (1 - f k) :=
        mul_le_mul_of_nonneg_left ih hfa1
      nlinarith
  have hsum_fin : ∀ s : Finset ℕ, ∑ k ∈ s, f k ≤ 7 / 12 := by
    intro s
    calc ∑ k ∈ s, f k
        ≤ ∑ k ∈ Finset.range (s.sup id + 1), f k :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (fun k hk => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hk)))
            (fun k _ _ => hf_nn k)
      _ ≤ 7 / 12 := hsum_range _
  have hsumm : Summable f := summable_of_sum_le hf_nn hsum_fin
  have hmult : Multipliable (fun p : ℕ => 1 - f p) := by
    have := Real.multipliable_one_add_of_summable (hsumm.neg)
    simpa [sub_eq_add_neg] using this
  have hge : 5 / 12 ≤ ∏' p : ℕ, (1 - f p) := by
    refine ge_of_tendsto hmult.hasProd ?_
    filter_upwards with s
    linarith [hprod_lb s, hsum_fin s]
  linarith

private lemma divisors_ge_one (N : ℕ) :
    (1 : ℝ) ≤ ∏ p ∈ N.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2) := by
  classical
  have hgen : ∀ s : Finset ℕ, (∀ p ∈ s, 2 < p) → (1 : ℝ) ≤ ∏ p ∈ s, ((p : ℝ) - 1) / ((p : ℝ) - 2) := by
    intro s hs
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha]
      have ha2 : (2 : ℝ) < (a : ℝ) := by exact_mod_cast hs a (Finset.mem_insert_self a s)
      have hfac : (1 : ℝ) ≤ ((a : ℝ) - 1) / ((a : ℝ) - 2) := (one_le_div (by linarith)).mpr (by linarith)
      have hrest := ih (fun p hp => hs p (Finset.mem_insert_of_mem hp))
      nlinarith
  exact hgen _ (fun p hp => (Finset.mem_filter.mp hp).2)

private lemma u_lt_iff {N x : ℕ} {α : ℝ} (hN : 2 ≤ N) (hx : 1 ≤ x) :
    (x : ℝ) < (N : ℝ) ^ α ↔ Real.log (x : ℝ) / Real.log (N : ℝ) < α := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hxpos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (show 0 < x by omega)
  have hL : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  rw [div_lt_iff₀ hL, ← Real.log_rpow hNpos]
  exact (Real.log_lt_log_iff hxpos (Real.rpow_pos_of_pos hNpos α)).symm

private lemma u_le_iff {N x : ℕ} {α : ℝ} (hN : 2 ≤ N) (hx : 1 ≤ x) :
    (N : ℝ) ^ α ≤ (x : ℝ) ↔ α ≤ Real.log (x : ℝ) / Real.log (N : ℝ) := by
  rw [← not_lt, ← not_lt, u_lt_iff hN hx]

private lemma mass_eq_massOfBands (v : List ℕ) (g0 g1 g2 : ℕ)
    (hs0 : (([4, 3, 2, 1, 0] : List ℕ).flatMap (fun i => List.replicate (v[i]?.getD 0) i))[0]?.getD 0 = g0)
    (hs1 : (([4, 3, 2, 1, 0] : List ℕ).flatMap (fun i => List.replicate (v[i]?.getD 0) i))[1]?.getD 0 = g1)
    (hs2 : (([4, 3, 2, 1, 0] : List ℕ).flatMap (fun i => List.replicate (v[i]?.getD 0) i))[2]?.getD 0 = g2) :
    let endpoints : Array ℕ := #[2880, 4960, 6250, 7424, 9280, 32000]
    let d := 3 - 1
    let slots := ([4, 3, 2, 1, 0] : List ℕ).flatMap (fun i => List.replicate (v[i]?.getD 0) i)
    let slot : Fin (d + 1) → ℕ := fun i => slots[i.val]?.getD 0
    let band : ℕ → Set ℝ := fun g =>
      Set.Ico (((endpoints[g]?.getD 0 : ℕ) : ℝ) / 32000) (((endpoints[g + 1]?.getD 0 : ℕ) : ℝ) / 32000)
    let region : Set (Fin d → ℝ) :=
      {t | (∀ i : Fin d, t i ∈ band (slot i.castSucc)) ∧
        1 - (∑ i, t i) ∈ band (slot (Fin.last d))}
    (∫ t in region, (∏ i, 1 / t i) * (1 / (1 - ∑ i, t i))) =
      massOfBands
        (((endpoints[g0]?.getD 0 : ℕ) : ℝ) / 32000) (((endpoints[g0 + 1]?.getD 0 : ℕ) : ℝ) / 32000)
        (((endpoints[g1]?.getD 0 : ℕ) : ℝ) / 32000) (((endpoints[g1 + 1]?.getD 0 : ℕ) : ℝ) / 32000)
        (((endpoints[g2]?.getD 0 : ℕ) : ℝ) / 32000) (((endpoints[g2 + 1]?.getD 0 : ℕ) : ℝ) / 32000) := by
  intro endpoints d slots slot band region
  have hreg : region = {t : Fin 2 → ℝ |
      t 0 ∈ Set.Ico (((endpoints[g0]?.getD 0 : ℕ) : ℝ) / 32000) (((endpoints[g0 + 1]?.getD 0 : ℕ) : ℝ) / 32000) ∧
      t 1 ∈ Set.Ico (((endpoints[g1]?.getD 0 : ℕ) : ℝ) / 32000) (((endpoints[g1 + 1]?.getD 0 : ℕ) : ℝ) / 32000) ∧
      1 - (t 0 + t 1) ∈ Set.Ico (((endpoints[g2]?.getD 0 : ℕ) : ℝ) / 32000) (((endpoints[g2 + 1]?.getD 0 : ℕ) : ℝ) / 32000)} := by
    ext t
    simp only [region, Set.mem_setOf_eq, Fin.sum_univ_two, band, slot, slots, d]
    constructor
    · intro ⟨h1, h2⟩
      refine ⟨?_, ?_, ?_⟩
      · have := h1 0; simp only [Fin.castSucc_zero, Fin.val_zero, hs0] at this; exact this
      · have := h1 1; simp only [Fin.castSucc_one, Fin.val_one, hs1] at this; exact this
      · rw [Fin.sum_univ_two] at h2; simp only [Fin.val_last, hs2] at h2; exact h2
    · intro ⟨h0, h1, h2⟩
      refine ⟨fun i => ?_, ?_⟩
      · fin_cases i
        · change t 0 ∈ Set.Ico _ _; exact (show (([4, 3, 2, 1, 0] : List ℕ).flatMap (fun i => List.replicate (v[i]?.getD 0) i))[0]?.getD 0 = g0 from hs0) ▸ h0
        · change t 1 ∈ Set.Ico _ _; exact (show (([4, 3, 2, 1, 0] : List ℕ).flatMap (fun i => List.replicate (v[i]?.getD 0) i))[1]?.getD 0 = g1 from hs1) ▸ h1
      · rw [Fin.sum_univ_two]; simp only [Fin.val_last, hs2]; exact h2
  have hfn : ∀ t : Fin 2 → ℝ, (∏ i : Fin 2, 1 / t i) * (1 / (1 - ∑ i : Fin 2, t i)) =
      (1 / t 0) * (1 / t 1) * (1 / (1 - (t 0 + t 1))) := by
    intro t
    rw [Fin.prod_univ_two, Fin.sum_univ_two]
  unfold massOfBands
  rw [hreg]
  exact MeasureTheory.setIntegral_congr_fun
    (by
      refine ((measurableSet_Ico.preimage (measurable_pi_apply 0)).inter
        ((measurableSet_Ico.preimage (measurable_pi_apply 1)).inter
          (measurableSet_Ico.preimage (measurable_const.sub ((measurable_pi_apply 0).add (measurable_pi_apply 1)))))))
    (fun t _ => hfn t)

private lemma log_log_div_log_le {L : ℝ} (hL : 0 < L) :
    Real.log L / L ≤ 2 / Real.sqrt L := by
  have hsq : 0 < Real.sqrt L := Real.sqrt_pos.mpr hL
  have hlog_sq : Real.log L = 2 * Real.log (Real.sqrt L) := by
    conv_lhs => rw [← Real.sq_sqrt hL.le]
    rw [Real.log_pow]
    norm_num
  have hle : Real.log (Real.sqrt L) ≤ Real.sqrt L := by
    linarith [Real.log_le_sub_one_of_pos hsq]
  rw [hlog_sq, div_le_div_iff₀ hL hsq]
  have hLsq : Real.sqrt L * Real.sqrt L = L := Real.mul_self_sqrt hL.le
  nlinarith

private lemma occupation_triple_cases {N q r p : ℕ}
    (hN : 2 ≤ N) (hq : 1 ≤ q) (hr : 1 ≤ r) (hp : 1 ≤ p)
    (hqr : q ≤ r)
    (hqu : 25 / 128 ≤ Real.log (q : ℝ) / Real.log (N : ℝ))
    (hru : 1 / 4 ≤ Real.log (r : ℝ) / Real.log (N : ℝ))
    (hpu : 0.29 ≤ Real.log (p : ℝ) / Real.log (N : ℝ)) :
    let factorClass : ℕ → Fin 5 := fun x =>
      if (x : ℝ) < (N : ℝ) ^ (31 / 200 : ℝ) then 0
      else if (x : ℝ) < (N : ℝ) ^ (25 / 128 : ℝ) then 1
      else if (x : ℝ) < (N : ℝ) ^ (29 / 125 : ℝ) then 2
      else if (x : ℝ) < (N : ℝ) ^ (29 / 100 : ℝ) then 3
      else 4
    let occ : List ℕ :=
      let c := [q, r, p].map factorClass
      [c.count 0, c.count 1, c.count 2, c.count 3, c.count 4]
    let P : ℝ :=
      let uq := Real.log (q : ℝ) / Real.log (N : ℝ)
      let ur := Real.log (r : ℝ) / Real.log (N : ℝ)
      if uq < 0.232 then (if ur < 0.29 then (0.054368 : ℝ) else 0.125056)
      else if uq < 0.29 then (if ur < 0.29 then 0.1216 else 0.1554)
      else 1 / 6
    (occ = [0, 0, 1, 1, 1] ∧ P = 0.054368) ∨
    (occ = [0, 0, 1, 0, 2] ∧ P = 0.125056) ∨
    (occ = [0, 0, 0, 2, 1] ∧ P = 0.1216) ∨
    (occ = [0, 0, 0, 1, 2] ∧ P = 0.1554) ∨
    (occ = [0, 0, 0, 0, 3] ∧ P = 1 / 6) := by
  intro factorClass occ P
  have hL : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have hqru : Real.log (q : ℝ) / Real.log (N : ℝ) ≤ Real.log (r : ℝ) / Real.log (N : ℝ) :=
    div_le_div_of_nonneg_right (Real.log_le_log (by positivity) (by exact_mod_cast hqr)) hL.le
  have hfc_p : factorClass p = 4 := by
    dsimp [factorClass]
    rw [if_neg (fun h => by linarith [(u_lt_iff hN hp).mp h]),
        if_neg (fun h => by linarith [(u_lt_iff hN hp).mp h]),
        if_neg (fun h => by linarith [(u_lt_iff hN hp).mp h]),
        if_neg (fun h => by linarith [(u_lt_iff hN hp).mp h])]
  have hfc_r : factorClass r = if Real.log (r : ℝ) / Real.log (N : ℝ) < 29 / 100 then 3 else 4 := by
    dsimp [factorClass]
    rw [if_neg (fun h => by linarith [(u_lt_iff hN hr).mp h]),
        if_neg (fun h => by linarith [(u_lt_iff hN hr).mp h]),
        if_neg (fun h => by linarith [(u_lt_iff hN hr).mp h])]
    by_cases h1 : Real.log (r : ℝ) / Real.log (N : ℝ) < 29 / 100
    · rw [if_pos ((u_lt_iff hN hr).mpr h1), if_pos h1]
    · rw [if_neg (fun h => h1 ((u_lt_iff hN hr).mp h)), if_neg h1]
  have hfc_q : factorClass q =
      if Real.log (q : ℝ) / Real.log (N : ℝ) < 29 / 125 then 2
      else if Real.log (q : ℝ) / Real.log (N : ℝ) < 29 / 100 then 3
      else 4 := by
    dsimp [factorClass]
    rw [if_neg (fun h => by linarith [(u_lt_iff hN hq).mp h]),
        if_neg (fun h => by linarith [(u_lt_iff hN hq).mp h])]
    by_cases h1 : Real.log (q : ℝ) / Real.log (N : ℝ) < 29 / 125
    · rw [if_pos ((u_lt_iff hN hq).mpr h1), if_pos h1]
    · rw [if_neg (fun h => h1 ((u_lt_iff hN hq).mp h)), if_neg h1]
      by_cases h2 : Real.log (q : ℝ) / Real.log (N : ℝ) < 29 / 100
      · rw [if_pos ((u_lt_iff hN hq).mpr h2), if_pos h2]
      · rw [if_neg (fun h => h2 ((u_lt_iff hN hq).mp h)), if_neg h2]
  dsimp [occ, P]
  simp only [List.map_cons, List.map_nil]
  rw [hfc_q, hfc_r, hfc_p]
  by_cases hq1 : Real.log (q : ℝ) / Real.log (N : ℝ) < 29 / 125
  · by_cases hr1 : Real.log (r : ℝ) / Real.log (N : ℝ) < 29 / 100
    · left
      simp only [hq1, hr1, ↓reduceIte, show Real.log (q : ℝ) / Real.log (N : ℝ) < 0.232 by linarith,
        show Real.log (r : ℝ) / Real.log (N : ℝ) < 0.29 by linarith]
      decide +kernel
    · right; left
      simp only [hq1, hr1, ↓reduceIte, show Real.log (q : ℝ) / Real.log (N : ℝ) < 0.232 by linarith,
        show ¬Real.log (r : ℝ) / Real.log (N : ℝ) < 0.29 by linarith]
      decide +kernel
  · by_cases hq2 : Real.log (q : ℝ) / Real.log (N : ℝ) < 29 / 100
    · by_cases hr1 : Real.log (r : ℝ) / Real.log (N : ℝ) < 29 / 100
      · right; right; left
        simp only [hq1, hq2, hr1, ↓reduceIte,
          show ¬Real.log (q : ℝ) / Real.log (N : ℝ) < 0.232 by linarith,
          show Real.log (q : ℝ) / Real.log (N : ℝ) < 0.29 by linarith,
          show Real.log (r : ℝ) / Real.log (N : ℝ) < 0.29 by linarith]
        decide +kernel
      · right; right; right; left
        simp only [hq1, hq2, hr1, ↓reduceIte,
          show ¬Real.log (q : ℝ) / Real.log (N : ℝ) < 0.232 by linarith,
          show Real.log (q : ℝ) / Real.log (N : ℝ) < 0.29 by linarith,
          show ¬Real.log (r : ℝ) / Real.log (N : ℝ) < 0.29 by linarith]
        decide +kernel
    · have hr2 : ¬Real.log (r : ℝ) / Real.log (N : ℝ) < 29 / 100 := by linarith
      right; right; right; right
      simp only [hq1, hq2, hr2, ↓reduceIte,
        show ¬Real.log (q : ℝ) / Real.log (N : ℝ) < 0.232 by linarith,
        show ¬Real.log (q : ℝ) / Real.log (N : ℝ) < 0.29 by linarith]
      decide +kernel

set_option maxHeartbeats 800000 in
theorem Conjectures.Goldbach.RoughPaidTripleNetSum : (by
  classical
  exact
    let C : ℝ := ∏' p : ℕ, if p.Prime ∧ 2 < p then 1-1/((p:ℝ)-1)^2 else 1
    let Y := fun N : ℕ =>
      2*C*(∏ p ∈ N.primeFactors.filter (fun p => 2 < p), ((p:ℝ)-1)/((p:ℝ)-2))*N/(Real.log N)^2
    let I := fun N : ℕ => (Finset.Ico 2 N).filter (fun n => (N-n).Prime)
    let X := fun n : ℕ => n.primeFactorsList.map (fun p => Real.log (p:ℝ) / Real.log (n:ℝ))
    let b := fun n : ℕ => max (((X n).foldr
      (fun x (F : ℝ → ℝ) (t : ℝ) => F (t+x) - F (t-x)) (fun t : ℝ => (max t 0)^2)) 0) 0
    let good := fun (N n : ℕ) (η : ℝ) =>
      Squarefree n ∧ n.Coprime N ∧ (N:ℝ) ≤ (n:ℝ)*(Real.log (N:ℝ))^3 ∧
      (N:ℝ) ≤ ((N-n:ℕ):ℝ)*(Real.log (N:ℝ))^3 ∧
      (N:ℝ)^η ≤ (n.minFac:ℝ)
    let E := fun (η : ℝ) (N : ℕ) => (I N).filter (fun n => good N n η)
    let a := fun N n : ℕ =>
      if ¬ n.Prime ∧ n.minFac^3 < N ∧ N ≤ n.minFac^4 then (1/2:ℝ) else 0
    let s := fun N n : ℕ =>
      if ∃ u v w : ℕ, u.Prime ∧ v.Prime ∧ w.Prime ∧ u < v ∧ v < w ∧
        n = u*v*w ∧ u^4 ≤ N ∧ N < u^5 ∧ N < (u*v)^2 ∧
        (u*v).Coprime N ∧ N < 3*n ∧ 3*n < 2*N then (12/25:ℝ) else 0
    let paid := fun N n : ℕ => a N n ≠ 0 ∨ s N n ≠ 0
    ∀ η : ℝ, 0 < η → η ≤ 0.01 →
    ∀ ε : ℝ, 0 < ε → ∃ M : ℕ, ∀ N : ℕ, M ≤ N → Even N →
      (∑ n ∈ E η N, if n.primeFactorsList.length = 3 ∧ paid N n
        then b n - (a N n + s N n) else 0) ≤ (0.176211+ε)*Y N) := by
  classical
  intro C Y I X b good E a s paid η _hη0 _hη1 ε hε
  have hwang := Conjectures.Goldbach.PortWangRefinedOccupationAsymptoticUpperPremise
  have hprices := Conjectures.Goldbach.RoughTripleOccupationPrices
  dsimp only at hwang hprices
  let factorClass : ℕ → ℕ → Fin 5 := fun N q =>
    if (q : ℝ) < (N : ℝ) ^ (31 / 200 : ℝ) then 0
    else if (q : ℝ) < (N : ℝ) ^ (25 / 128 : ℝ) then 1
    else if (q : ℝ) < (N : ℝ) ^ (29 / 125 : ℝ) then 2
    else if (q : ℝ) < (N : ℝ) ^ (29 / 100 : ℝ) then 3
    else 4
  let occupation : ℕ → ℕ → List ℕ := fun N m =>
    let c := m.primeFactorsList.map (factorClass N)
    [c.count 0, c.count 1, c.count 2, c.count 3, c.count 4]
  let applies : ℕ → ℕ → Prop := fun N p =>
    let m := N - p
    p.Prime ∧ ¬ p ∣ N ∧ 2 ≤ m ∧ Squarefree m ∧
      ∀ q ∈ m.primeFactorsList, (N : ℝ) ^ (9 / 100 : ℝ) ≤ (q : ℝ)
  let defect : ℕ → ℝ := fun p => if p.Prime ∧ 2 < p then 1 / ((p : ℝ) - 1) ^ 2 else 0
  let universal : ℝ := ∏' p : ℕ, (1 - defect p)
  let divisors : ℕ → ℝ := fun N =>
    ∏ p ∈ N.primeFactors.filter (2 < ·), ((p : ℝ) - 1) / ((p : ℝ) - 2)
  let H : ℕ → ℝ := fun N => universal * divisors N * (N : ℝ) / Real.log (N : ℝ) ^ 2
  let normalized : (ℕ × List ℕ) → ℕ → ℝ := fun c N =>
    ((Finset.range N).filter (fun p =>
      applies N p ∧ ((N - p).primeFactorsList.length, occupation N (N - p)) = c)).card / H N
  let compositions : ℕ → ℕ → List (List ℕ) := fun total width =>
    (Nat.rec (motive := fun _ => ℕ → List (List ℕ))
      (fun t => if t = 0 then [[]] else [])
      (fun _ prev t => (List.range (t + 1)).flatMap (fun k => (prev (t - k)).map (k :: ·)))
      width) total
  let cases : List (ℕ × List ℕ) :=
    (List.range 9).flatMap (fun k => (compositions (k + 3) 5).map (k + 3, ·))
  let endpoints : Array ℕ := #[2880, 4960, 6250, 7424, 9280, 32000]
  let mass : ℕ → List ℕ → ℝ := fun rank v =>
    let d := rank - 1
    let slots := ([4, 3, 2, 1, 0] : List ℕ).flatMap (fun i => List.replicate (v[i]?.getD 0) i)
    let slot : Fin (d + 1) → ℕ := fun i => slots[i.val]?.getD 0
    let band : ℕ → Set ℝ := fun g =>
      Set.Ico ((endpoints[g]?.getD 0 : ℝ) / 32000) ((endpoints[g + 1]?.getD 0 : ℝ) / 32000)
    let region : Set (Fin d → ℝ) :=
      {t | (∀ i : Fin d, t i ∈ band (slot i.castSucc)) ∧
        1 - (∑ i, t i) ∈ band (slot (Fin.last d))}
    ∫ t in region, (∏ i, 1 / t i) * (1 / (1 - ∑ i, t i))
  have hY_eq : ∀ N : ℕ, Y N = 2 * H N := by
    intro N
    have hC_eq : C = universal := by
      dsimp [C, universal, defect]
      congr 1; ext p; split_ifs <;> ring
    dsimp [Y, H, divisors]
    rw [hC_eq]; ring
  have hC_pos : 0 < universal := by
    have : universal = ∏' p : ℕ, if p.Prime ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1 := by
      dsimp [universal, defect]; congr 1; ext p; split_ifs <;> ring
    rw [this]; exact singular_series_pos
  -- Five occupation vectors
  let v1 : List ℕ := [0, 0, 1, 1, 1]
  let v2 : List ℕ := [0, 0, 1, 0, 2]
  let v3 : List ℕ := [0, 0, 0, 2, 1]
  let v4 : List ℕ := [0, 0, 0, 1, 2]
  let v5 : List ℕ := [0, 0, 0, 0, 3]
  let ε' : ℝ := min (ε / 2) 1
  have hε'_pos : 0 < ε' := lt_min (by linarith) (by norm_num)
  have hε'_le1 : ε' ≤ 1 := min_le_right _ _
  have hε'_le : ε' ≤ ε / 2 := min_le_left _ _
  have hmem1 : (3, v1) ∈ cases := by decide +kernel
  have hmem2 : (3, v2) ∈ cases := by decide +kernel
  have hmem3 : (3, v3) ∈ cases := by decide +kernel
  have hmem4 : (3, v4) ∈ cases := by decide +kernel
  have hmem5 : (3, v5) ∈ cases := by decide +kernel
  obtain ⟨M1, hM1⟩ := hwang (3, v1) hmem1 ε' hε'_pos
  obtain ⟨M2, hM2⟩ := hwang (3, v2) hmem2 ε' hε'_pos
  obtain ⟨M3, hM3⟩ := hwang (3, v3) hmem3 ε' hε'_pos
  obtain ⟨M4, hM4⟩ := hwang (3, v4) hmem4 ε' hε'_pos
  obtain ⟨M5, hM5⟩ := hwang (3, v5) hmem5 ε' hε'_pos
  let δ : ℝ := ε / 8
  have hδ_pos : 0 < δ := by dsimp [δ]; linarith
  let L0 : ℝ := max 3600 ((48 / δ) ^ 2)
  let M0 : ℕ := max 3 (Nat.ceil (Real.exp L0))
  refine ⟨max (max (max M1 M2) (max M3 M4)) (max M5 M0), fun N hN hEven => ?_⟩
  have hNM1 : M1 ≤ N := by omega
  have hNM2 : M2 ≤ N := by omega
  have hNM3 : M3 ≤ N := by omega
  have hNM4 : M4 ≤ N := by omega
  have hNM5 : M5 ≤ N := by omega
  have hNM0 : M0 ≤ N := by omega
  have hN3 : 3 ≤ N := le_trans (le_max_left _ _) hNM0
  have hN2 : 2 ≤ N := by omega
  have hNexp : Real.exp L0 ≤ (N : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_trans (le_max_right _ _) hNM0))
  have hL_ge : L0 ≤ Real.log (N : ℝ) := by
    have := Real.log_le_log (Real.exp_pos L0) hNexp
    rwa [Real.log_exp] at this
  have hL_3600 : (3600 : ℝ) ≤ Real.log (N : ℝ) := (le_max_left _ _).trans hL_ge
  have hL_pos : 0 < Real.log (N : ℝ) := by linarith
  have hL_δ : (48 / δ) ^ 2 ≤ Real.log (N : ℝ) := (le_max_right _ _).trans hL_ge
  have hsqrt_ge : 48 / δ ≤ Real.sqrt (Real.log (N : ℝ)) := by
    rw [show (48 / δ : ℝ) = Real.sqrt ((48 / δ) ^ 2) from
      (Real.sqrt_sq (by positivity)).symm]
    exact Real.sqrt_le_sqrt hL_δ
  have hloglog_bound : 24 * Real.log (Real.log (N : ℝ)) / Real.log (N : ℝ) ≤ δ := by
    have h1 := log_log_div_log_le hL_pos
    have h2 : 48 / Real.sqrt (Real.log (N : ℝ)) ≤ δ := by
      have hsqp : 0 < Real.sqrt (Real.log (N : ℝ)) := Real.sqrt_pos.mpr hL_pos
      rw [div_le_iff₀ hsqp]
      have := (div_le_iff₀ hδ_pos).mp hsqrt_ge
      linarith
    calc 24 * Real.log (Real.log (N : ℝ)) / Real.log (N : ℝ)
        = 24 * (Real.log (Real.log (N : ℝ)) / Real.log (N : ℝ)) := by ring
      _ ≤ 24 * (2 / Real.sqrt (Real.log (N : ℝ))) := mul_le_mul_of_nonneg_left h1 (by norm_num)
      _ = 48 / Real.sqrt (Real.log (N : ℝ)) := by ring
      _ ≤ δ := h2
  have h01 : 24 * Real.log (Real.log (N : ℝ)) / Real.log (N : ℝ) ≤ 0.8 := by
    have h1 := log_log_div_log_le hL_pos
    have hsq60 : (60 : ℝ) ≤ Real.sqrt (Real.log (N : ℝ)) := by
      rw [show (60 : ℝ) = Real.sqrt (3600) by norm_num]
      exact Real.sqrt_le_sqrt hL_3600
    have hsqp : 0 < Real.sqrt (Real.log (N : ℝ)) := by linarith
    have h2 : 48 / Real.sqrt (Real.log (N : ℝ)) ≤ 0.8 := by
      rw [div_le_iff₀ hsqp]; linarith
    calc 24 * Real.log (Real.log (N : ℝ)) / Real.log (N : ℝ)
        = 24 * (Real.log (Real.log (N : ℝ)) / Real.log (N : ℝ)) := by ring
      _ ≤ 24 * (2 / Real.sqrt (Real.log (N : ℝ))) := mul_le_mul_of_nonneg_left h1 (by norm_num)
      _ = 48 / Real.sqrt (Real.log (N : ℝ)) := by ring
      _ ≤ 0.8 := h2
  have hH_pos : 0 < H N := by
    dsimp [H]
    have hd : 0 < divisors N := lt_of_lt_of_le (by norm_num) (divisors_ge_one N)
    have hNp : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
    positivity
  -- Bound the 5 mass values
  have hm1 : mass 3 v1 ≤ 14599467 / 200000000 := by
    have heq := mass_eq_massOfBands v1 4 3 2 rfl rfl rfl
    change mass 3 v1 = _ at heq
    rw [heq]; norm_num; exact mass_ABC_le
  have hm2 : mass 3 v2 ≤ 117700279 / 500000000 := by
    have heq := mass_eq_massOfBands v2 4 4 2 rfl rfl rfl
    change mass 3 v2 = _ at heq
    rw [heq]; norm_num; exact mass_ACC_le
  have hm3 : mass 3 v3 ≤ 51978473 / 500000000 := by
    have heq := mass_eq_massOfBands v3 4 3 3 rfl rfl rfl
    change mass 3 v3 = _ at heq
    rw [heq]; norm_num; exact mass_BBC_le
  have hm4 : mass 3 v4 ≤ 66065661 / 250000000 := by
    have heq := mass_eq_massOfBands v4 4 4 3 rfl rfl rfl
    change mass 3 v4 = _ at heq
    rw [heq]; norm_num; exact mass_BCC_le
  have hm5 : mass 3 v5 ≤ 115498251 / 500000000 := by
    have heq := mass_eq_massOfBands v5 4 4 4 rfl rfl rfl
    change mass 3 v5 = _ at heq
    rw [heq]; norm_num; exact mass_CCC_le
  -- Bound the 5 cardinalities
  let cardOf : List ℕ → ℝ := fun v =>
    (((Finset.range N).filter (fun p =>
      applies N p ∧ ((N - p).primeFactorsList.length, occupation N (N - p)) = (3, v))).card : ℝ)
  have hcard_le : ∀ v : List ℕ, ∀ M : ℕ,
      (∀ N' ≥ M, Even N' → normalized (3, v) N' ≤
        (678273257 / 100000000 : ℝ) * mass 3 v / ((v.map Nat.factorial).prod : ℝ) + ε') →
      M ≤ N →
      cardOf v ≤ ((678273257 / 100000000 : ℝ) * mass 3 v / ((v.map Nat.factorial).prod : ℝ) + ε') * H N := by
    intro v M hM hMN
    have := hM N hMN hEven
    dsimp [normalized] at this
    exact (div_le_iff₀ hH_pos).mp this
  have hc1 : cardOf v1 ≤ ((678273257 / 100000000 : ℝ) * (14599467 / 200000000) / 1 + ε') * H N := by
    have h := hcard_le v1 M1 hM1 hNM1
    have hfac : ((v1.map Nat.factorial).prod : ℝ) = 1 := by norm_num [v1]
    rw [hfac] at h
    exact h.trans (mul_le_mul_of_nonneg_right (by linarith) hH_pos.le)
  have hc2 : cardOf v2 ≤ ((678273257 / 100000000 : ℝ) * (117700279 / 500000000) / 2 + ε') * H N := by
    have h := hcard_le v2 M2 hM2 hNM2
    have hfac : ((v2.map Nat.factorial).prod : ℝ) = 2 := by norm_num [v2]
    rw [hfac] at h
    exact h.trans (mul_le_mul_of_nonneg_right (by linarith) hH_pos.le)
  have hc3 : cardOf v3 ≤ ((678273257 / 100000000 : ℝ) * (51978473 / 500000000) / 2 + ε') * H N := by
    have h := hcard_le v3 M3 hM3 hNM3
    have hfac : ((v3.map Nat.factorial).prod : ℝ) = 2 := by norm_num [v3]
    rw [hfac] at h
    exact h.trans (mul_le_mul_of_nonneg_right (by linarith) hH_pos.le)
  have hc4 : cardOf v4 ≤ ((678273257 / 100000000 : ℝ) * (66065661 / 250000000) / 2 + ε') * H N := by
    have h := hcard_le v4 M4 hM4 hNM4
    have hfac : ((v4.map Nat.factorial).prod : ℝ) = 2 := by norm_num [v4]
    rw [hfac] at h
    exact h.trans (mul_le_mul_of_nonneg_right (by linarith) hH_pos.le)
  have hc5 : cardOf v5 ≤ ((678273257 / 100000000 : ℝ) * (115498251 / 500000000) / 6 + ε') * H N := by
    have h := hcard_le v5 M5 hM5 hNM5
    have hfac : ((v5.map Nat.factorial).prod : ℝ) = 6 := by norm_num [v5]
    rw [hfac] at h
    exact h.trans (mul_le_mul_of_nonneg_right (by linarith) hH_pos.le)
  -- Partition the sum by occupation vector
  let S : Finset ℕ := (E η N).filter (fun n => n.primeFactorsList.length = 3 ∧ paid N n)
  let SOf : List ℕ → Finset ℕ := fun v => S.filter (fun n => occupation N n = v)
  have hS_info : ∀ n ∈ S,
      (occupation N n = v1 ∧ b n - (a N n + s N n) ≤ 0.054368 + δ) ∨
      (occupation N n = v2 ∧ b n - (a N n + s N n) ≤ 0.125056 + δ) ∨
      (occupation N n = v3 ∧ b n - (a N n + s N n) ≤ 0.1216 + δ) ∨
      (occupation N n = v4 ∧ b n - (a N n + s N n) ≤ 0.1554 + δ) ∨
      (occupation N n = v5 ∧ b n - (a N n + s N n) ≤ 1 / 6 + δ) := by
    intro n hn
    obtain ⟨hnE, hlen, hpaid⟩ := Finset.mem_filter.mp hn
    obtain ⟨hnI, hgood⟩ := Finset.mem_filter.mp hnE
    obtain ⟨hnb, hprime⟩ := Finset.mem_filter.mp hnI
    obtain ⟨hn2, hnN⟩ := Finset.mem_Ico.mp hnb
    have hnsize : (N : ℝ) ≤ (n : ℝ) * Real.log (N : ℝ) ^ 3 := hgood.2.2.1
    have hn_log : Real.log (N : ℝ) ≤ Real.log (n : ℝ) + 3 * Real.log (Real.log (N : ℝ)) := by
      have h1 := Real.log_le_log (by exact_mod_cast (show 0 < N by omega)) hnsize
      have hnne : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
      rw [Real.log_mul hnne (pow_pos hL_pos 3).ne', Real.log_pow] at h1
      simpa using h1
    have h1_u : 8 * (1 - Real.log (n : ℝ) / Real.log (N : ℝ)) ≤
        24 * Real.log (Real.log (N : ℝ)) / Real.log (N : ℝ) := by
      have : 1 - Real.log (n : ℝ) / Real.log (N : ℝ) ≤
          3 * Real.log (Real.log (N : ℝ)) / Real.log (N : ℝ) := by
        rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hL_pos]
        linarith
      have he : 8 * (3 * Real.log (Real.log (N : ℝ)) / Real.log (N : ℝ)) =
          24 * Real.log (Real.log (N : ℝ)) / Real.log (N : ℝ) := by ring
      linarith
    have h9 : 0.9 ≤ Real.log (n : ℝ) / Real.log (N : ℝ) := by linarith
    match hl : n.primeFactorsList with
    | [q, r, p] =>
      have hp_res := hprices N n q r p hn2 hnN hprime hl h9 hpaid
      have hq_pr : q.Prime := Nat.prime_of_mem_primeFactorsList (n := n) (by simp [hl])
      have hr_pr : r.Prime := Nat.prime_of_mem_primeFactorsList (n := n) (by simp [hl])
      have hp_pr : p.Prime := Nat.prime_of_mem_primeFactorsList (n := n) (by simp [hl])
      have hord := (Nat.primeFactorsList_sorted n).pairwise
      rw [hl] at hord
      simp at hord
      have hqr : q ≤ r := hord.1.1
      have hcases := occupation_triple_cases hN2 hq_pr.one_le hr_pr.one_le hp_pr.one_le hqr
        hp_res.1 hp_res.2.1 hp_res.2.2.1
      have hbw : b n - (a N n + s N n) ≤
          (if Real.log (q : ℝ) / Real.log (N : ℝ) < 0.232 then
            (if Real.log (r : ℝ) / Real.log (N : ℝ) < 0.29 then (0.054368 : ℝ) else 0.125056)
           else if Real.log (q : ℝ) / Real.log (N : ℝ) < 0.29 then
            (if Real.log (r : ℝ) / Real.log (N : ℝ) < 0.29 then 0.1216 else 0.1554)
           else 1 / 6) + δ := by
        linarith [hp_res.2.2.2.2.2, h1_u, hloglog_bound]
      have hocc_eq : occupation N n =
          let c := [q, r, p].map (factorClass N)
          [c.count 0, c.count 1, c.count 2, c.count 3, c.count 4] := by
        dsimp [occupation]; rw [hl]
      rw [hocc_eq]
      rcases hcases with ⟨ho, hP⟩ | ⟨ho, hP⟩ | ⟨ho, hP⟩ | ⟨ho, hP⟩ | ⟨ho, hP⟩
      · left; exact ⟨ho, by linarith⟩
      · right; left; exact ⟨ho, by linarith⟩
      · right; right; left; exact ⟨ho, by linarith⟩
      · right; right; right; left; exact ⟨ho, by linarith⟩
      · right; right; right; right; exact ⟨ho, by linarith⟩
    | [] => simp [hl] at hlen
    | [_] => simp [hl] at hlen
    | [_, _] => simp [hl] at hlen
    | _ :: _ :: _ :: _ :: _ => simp [hl] at hlen
  have hSOf_card : ∀ v : List ℕ, ((SOf v).card : ℝ) ≤ cardOf v := by
    intro v
    apply Nat.cast_le.mpr
    dsimp [SOf]
    refine Finset.card_le_card_of_injOn (fun n => N - n) ?_ ?_
    · intro n hn
      obtain ⟨hnS, hocc⟩ := Finset.mem_filter.mp hn
      obtain ⟨hnE, hlen, hpaid⟩ := Finset.mem_filter.mp hnS
      obtain ⟨hnI, hgood⟩ := Finset.mem_filter.mp hnE
      obtain ⟨hnb, hprime⟩ := Finset.mem_filter.mp hnI
      obtain ⟨hn2, hnN⟩ := Finset.mem_Ico.mp hnb
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (show N - n < N by omega), ?_, ?_⟩
      · refine ⟨hprime, ?_, show 2 ≤ N - (N - n) by omega, ?_, ?_⟩
        · intro hdvd
          have hdn : (N - n) ∣ n := by
            have := Nat.dvd_sub hdvd (dvd_refl (N - n))
            rwa [Nat.sub_sub_self hnN.le] at this
          have h1 : (N - n) ∣ 1 := by
            rw [← hgood.2.1.gcd_eq_one]
            exact Nat.dvd_gcd hdn hdvd
          exact hprime.not_dvd_one h1
        · simpa [Nat.sub_sub_self hnN.le] using hgood.1
        · rw [Nat.sub_sub_self hnN.le]
          intro x hx
          have hnsize : (N : ℝ) ≤ (n : ℝ) * Real.log (N : ℝ) ^ 3 := hgood.2.2.1
          have hn_log : Real.log (N : ℝ) ≤ Real.log (n : ℝ) + 3 * Real.log (Real.log (N : ℝ)) := by
            have h1 := Real.log_le_log (by exact_mod_cast (show 0 < N by omega)) hnsize
            have hnne : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
            rw [Real.log_mul hnne (pow_pos hL_pos 3).ne', Real.log_pow] at h1
            simpa using h1
          have h9 : 0.9 ≤ Real.log (n : ℝ) / Real.log (N : ℝ) := by
            have h1_u : 1 - Real.log (n : ℝ) / Real.log (N : ℝ) ≤
                3 * Real.log (Real.log (N : ℝ)) / Real.log (N : ℝ) := by
              rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hL_pos]; linarith
            have he : 8 * (3 * Real.log (Real.log (N : ℝ)) / Real.log (N : ℝ)) =
                24 * Real.log (Real.log (N : ℝ)) / Real.log (N : ℝ) := by ring
            linarith
          match hl : n.primeFactorsList with
          | [q, r, p] =>
            have hp_res := hprices N n q r p hn2 hnN hprime hl h9 hpaid
            have hq_pr : q.Prime := Nat.prime_of_mem_primeFactorsList (n := n) (by simp [hl])
            have hord := (Nat.primeFactorsList_sorted n).pairwise
            rw [hl] at hord; simp at hord
            have hqx : q ≤ x := by
              rw [hl] at hx; simp at hx
              rcases hx with rfl | rfl | rfl <;> omega
            have hq_lb : (N : ℝ) ^ (9 / 100 : ℝ) ≤ (q : ℝ) :=
              (u_le_iff hN2 hq_pr.one_le).mpr (by linarith [hp_res.1])
            exact hq_lb.trans (by exact_mod_cast hqx)
          | [] => simp [hl] at hlen
          | [_] => simp [hl] at hlen
          | [_, _] => simp [hl] at hlen
          | _ :: _ :: _ :: _ :: _ => simp [hl] at hlen
      · rw [Nat.sub_sub_self hnN.le]
        exact Prod.ext hlen hocc
    · intro n1 hn1 n2 hn2 heq
      dsimp only at heq
      have h1 : n1 < N := (Finset.mem_Ico.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hn1).1).1).1).1).2
      have h2 : n2 < N := (Finset.mem_Ico.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hn2).1).1).1).1).2
      omega
  have hsum_le : ∑ n ∈ S, (b n - (a N n + s N n)) ≤
      (SOf v1).card * (0.054368 + δ) + (SOf v2).card * (0.125056 + δ) +
      (SOf v3).card * (0.1216 + δ) + (SOf v4).card * (0.1554 + δ) +
      (SOf v5).card * (1 / 6 + δ) := by
    let g : ℕ → ℝ := fun n =>
      (if occupation N n = v1 then (0.054368 + δ : ℝ) else 0) +
      (if occupation N n = v2 then (0.125056 + δ : ℝ) else 0) +
      (if occupation N n = v3 then (0.1216 + δ : ℝ) else 0) +
      (if occupation N n = v4 then (0.1554 + δ : ℝ) else 0) +
      (if occupation N n = v5 then (1 / 6 + δ : ℝ) else 0)
    calc ∑ n ∈ S, (b n - (a N n + s N n))
        ≤ ∑ n ∈ S, g n := by
          refine Finset.sum_le_sum fun n hn => ?_
          dsimp [g]
          rcases hS_info n hn with ⟨h1, hb⟩ | ⟨h2, hb⟩ | ⟨h3, hb⟩ | ⟨h4, hb⟩ | ⟨h5, hb⟩
          · simp [h1, v1, v2, v3, v4, v5]; linarith
          · simp [h2, v1, v2, v3, v4, v5]; linarith
          · simp [h3, v1, v2, v3, v4, v5]; linarith
          · simp [h4, v1, v2, v3, v4, v5]; linarith
          · simp [h5, v1, v2, v3, v4, v5]; linarith
      _ = _ := by
          simp only [g, Finset.sum_add_distrib, SOf]
          have hrewrite : ∀ v : List ℕ, ∀ c : ℝ,
              ∑ n ∈ S, (if occupation N n = v then c else 0) = ((S.filter (fun n => occupation N n = v)).card : ℝ) * c := by
            intro v c
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          simp_rw [hrewrite]
  have hgoal_eq : (∑ n ∈ E η N, if n.primeFactorsList.length = 3 ∧ paid N n
      then b n - (a N n + s N n) else 0) = ∑ n ∈ S, (b n - (a N n + s N n)) := by
    dsimp only [S]
    exact (Finset.sum_filter _ _).symm
  rw [hgoal_eq, hY_eq N]
  have hs1 : ((SOf v1).card : ℝ) * (0.054368 + δ) ≤ cardOf v1 * (0.054368 + δ) :=
    mul_le_mul_of_nonneg_right (hSOf_card v1) (by linarith)
  have hs2 : ((SOf v2).card : ℝ) * (0.125056 + δ) ≤ cardOf v2 * (0.125056 + δ) :=
    mul_le_mul_of_nonneg_right (hSOf_card v2) (by linarith)
  have hs3 : ((SOf v3).card : ℝ) * (0.1216 + δ) ≤ cardOf v3 * (0.1216 + δ) :=
    mul_le_mul_of_nonneg_right (hSOf_card v3) (by linarith)
  have hs4 : ((SOf v4).card : ℝ) * (0.1554 + δ) ≤ cardOf v4 * (0.1554 + δ) :=
    mul_le_mul_of_nonneg_right (hSOf_card v4) (by linarith)
  have hs5 : ((SOf v5).card : ℝ) * (1 / 6 + δ) ≤ cardOf v5 * (1 / 6 + δ) :=
    mul_le_mul_of_nonneg_right (hSOf_card v5) (by linarith)
  have hmul1 := mul_le_mul_of_nonneg_right hc1 (show (0 : ℝ) ≤ 0.054368 + δ by linarith)
  have hmul2 := mul_le_mul_of_nonneg_right hc2 (show (0 : ℝ) ≤ 0.125056 + δ by linarith)
  have hmul3 := mul_le_mul_of_nonneg_right hc3 (show (0 : ℝ) ≤ 0.1216 + δ by linarith)
  have hmul4 := mul_le_mul_of_nonneg_right hc4 (show (0 : ℝ) ≤ 0.1554 + δ by linarith)
  have hmul5 := mul_le_mul_of_nonneg_right hc5 (show (0 : ℝ) ≤ 1 / 6 + δ by linarith)
  have hcoef :
      ((678273257 / 100000000 : ℝ) * (14599467 / 200000000) / 1 + ε') * (0.054368 + δ) +
      ((678273257 / 100000000 : ℝ) * (117700279 / 500000000) / 2 + ε') * (0.125056 + δ) +
      ((678273257 / 100000000 : ℝ) * (51978473 / 500000000) / 2 + ε') * (0.1216 + δ) +
      ((678273257 / 100000000 : ℝ) * (66065661 / 250000000) / 2 + ε') * (0.1554 + δ) +
      ((678273257 / 100000000 : ℝ) * (115498251 / 500000000) / 6 + ε') * (1 / 6 + δ) ≤
      (0.176211 + ε) * 2 := by
    have hconst :
        (678273257 / 100000000 : ℝ) * (14599467 / 200000000) / 1 * 0.054368 +
        (678273257 / 100000000 : ℝ) * (117700279 / 500000000) / 2 * 0.125056 +
        (678273257 / 100000000 : ℝ) * (51978473 / 500000000) / 2 * 0.1216 +
        (678273257 / 100000000 : ℝ) * (66065661 / 250000000) / 2 * 0.1554 +
        (678273257 / 100000000 : ℝ) * (115498251 / 500000000) / 6 * (1 / 6) ≤ 0.176211 * 2 := by
      norm_num
    have hprod_ed : ε' * δ ≤ δ := by nlinarith only [hε'_le1, hδ_pos]
    have hδ_eq : δ = ε / 8 := rfl
    linarith only [hconst, hprod_ed, hε'_pos, hε'_le, hδ_pos, hε, hδ_eq]
  calc ∑ n ∈ S, (b n - (a N n + s N n))
      ≤ _ := hsum_le
    _ ≤ cardOf v1 * (0.054368 + δ) + cardOf v2 * (0.125056 + δ) +
        cardOf v3 * (0.1216 + δ) + cardOf v4 * (0.1554 + δ) + cardOf v5 * (1 / 6 + δ) := by
          linarith
    _ ≤ (((678273257 / 100000000 : ℝ) * (14599467 / 200000000) / 1 + ε') * (0.054368 + δ) +
         ((678273257 / 100000000 : ℝ) * (117700279 / 500000000) / 2 + ε') * (0.125056 + δ) +
         ((678273257 / 100000000 : ℝ) * (51978473 / 500000000) / 2 + ε') * (0.1216 + δ) +
         ((678273257 / 100000000 : ℝ) * (66065661 / 250000000) / 2 + ε') * (0.1554 + δ) +
         ((678273257 / 100000000 : ℝ) * (115498251 / 500000000) / 6 + ε') * (1 / 6 + δ)) * H N := by
          linarith
    _ ≤ ((0.176211 + ε) * 2) * H N := mul_le_mul_of_nonneg_right hcoef hH_pos.le
    _ = (0.176211 + ε) * (2 * H N) := by ring
