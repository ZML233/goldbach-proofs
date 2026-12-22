import Conjectures.TriangleLogSaving.Pf09.PartA

/-!
Part B for `Conjectures.TriangleLogSaving.Pf09`:
- 5-point cluster bound reduced to pairwise `W50` differences (`cluster5_bound`)
- Elementary CRT cross-difference counting lemma (`crt_diff_card_le`, `sum_cross_W50_le`)
- Collision error upper bound `E_ub` second-moment estimate (`sum_E_sq_le`)
-/

namespace Pf09
noncomputable section

open scoped BigOperators Classical
open Finset

def E_ub (X H q : ℕ) : ℝ :=
  ∑ h ∈ Ioc 0 H, ∑ k ∈ (Ioc 0 H).filter (fun k => h < k),
    if q ∈ hit X h ∩ hit X k then omegaI H (Nat.gcd h k) else 0

private lemma ite_nonneg {P : Prop} [Decidable P] {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ if P then x else 0 := by
  split_ifs
  · exact hx
  · exact le_rfl

private lemma pow50_le_pow100 : (2 : ℝ) ^ 50 ≤ (2 : ℝ) ^ 100 :=
  pow_le_pow_right₀ (by norm_num) (by norm_num)

private lemma one_le_pow100 : (1 : ℝ) ≤ (2 : ℝ) ^ 100 :=
  one_le_pow₀ (by norm_num)

private lemma V50_prime_le {p : ℕ} (hp : p.Prime) : (V p) ^ 50 ≤ (2 : ℝ) ^ 100 :=
  (pow_le_pow_left₀ (Vpos p).le (V_prime_le hp) 50).trans pow50_le_pow100

private def W4 (a b c : ℕ) : ℝ :=
  W50 a + W50 b + W50 c +
  W50 (if a < b then b - a else a - b) +
  W50 (if a < c then c - a else a - c) +
  W50 (if b < c then c - b else b - c)

private lemma W4_nonneg (a b c : ℕ) : 0 ≤ W4 a b c := by
  unfold W4
  have := W50_pos a; have := W50_pos b; have := W50_pos c
  have := W50_pos (if a < b then b - a else a - b)
  have := W50_pos (if a < c then c - a else a - c)
  have := W50_pos (if b < c then c - b else b - c)
  linarith

private def W5 (h1 k1 h2 k2 : ℕ) : ℝ :=
  W50 h1 + W50 k1 + W50 (k1 - h1) + W50 h2 + W50 k2 + W50 (k2 - h2) +
  (if h1 ≠ h2 then W50 (if h1 < h2 then h2 - h1 else h1 - h2) else 0) +
  (if h1 ≠ k2 then W50 (if h1 < k2 then k2 - h1 else h1 - k2) else 0) +
  (if k1 ≠ h2 then W50 (if k1 < h2 then h2 - k1 else k1 - h2) else 0) +
  (if k1 ≠ k2 then W50 (if k1 < k2 then k2 - k1 else k1 - k2) else 0)

private lemma W5_nonneg (h1 k1 h2 k2 : ℕ) : 0 ≤ W5 h1 k1 h2 k2 := by
  unfold W5
  have := W50_pos h1; have := W50_pos k1; have := W50_pos (k1 - h1)
  have := W50_pos h2; have := W50_pos k2; have := W50_pos (k2 - h2)
  have := ite_nonneg (P := h1 ≠ h2) (W50_pos (if h1 < h2 then h2 - h1 else h1 - h2)).le
  have := ite_nonneg (P := h1 ≠ k2) (W50_pos (if h1 < k2 then k2 - h1 else h1 - k2)).le
  have := ite_nonneg (P := k1 ≠ h2) (W50_pos (if k1 < h2 then h2 - k1 else k1 - h2)).le
  have := ite_nonneg (P := k1 ≠ k2) (W50_pos (if k1 < k2 then k2 - k1 else k1 - k2)).le
  linarith

/-! ### 1. Pairwise `W50` Bound for `≤ 5`-Point Clusters -/

lemma V5_diffProd_le_sum_W50 {A : Finset ℕ} (hA2 : 2 ≤ A.card) (hA5 : A.card ≤ 5) :
    (V (diffProd A)) ^ 5 ≤
      ∑ ab ∈ (A ×ˢ A).filter (fun ab => ab.1 < ab.2), W50 (ab.2 - ab.1) := by
  set pairs := (A ×ˢ A).filter (fun ab => ab.1 < ab.2)
  have hne : pairs.Nonempty := by
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < A.card)
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · exact ⟨(a, b), mem_filter.mpr ⟨mem_product.mpr ⟨ha, hb⟩, hlt⟩⟩
    · exact ⟨(b, a), mem_filter.mpr ⟨mem_product.mpr ⟨hb, ha⟩, hgt⟩⟩
  have hcard_le : pairs.card ≤ 10 := by
    have hdisj : Disjoint pairs (pairs.image Prod.swap) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hx2
      have h1 := (mem_filter.mp hx1).2
      have h2 := (mem_filter.mp hy).2
      dsimp at h1 h2
      omega
    have hsub : pairs ∪ pairs.image Prod.swap ⊆ A.offDiag := by
      intro x hx
      rcases mem_union.mp hx with h | h
      · obtain ⟨hp, hlt⟩ := mem_filter.mp h
        obtain ⟨h1, h2⟩ := mem_product.mp hp
        exact mem_offDiag.mpr ⟨h1, h2, by omega⟩
      · obtain ⟨⟨y1, y2⟩, hy, rfl⟩ := mem_image.mp h
        obtain ⟨hp, hlt⟩ := mem_filter.mp hy
        obtain ⟨h1, h2⟩ := mem_product.mp hp
        dsimp at hlt ⊢
        exact mem_offDiag.mpr ⟨h2, h1, by omega⟩
    have hswap : (pairs.image Prod.swap).card = pairs.card :=
      Finset.card_image_of_injective pairs Prod.swap_injective
    have hu : (pairs ∪ pairs.image Prod.swap).card ≤ A.offDiag.card := card_le_card hsub
    rw [card_union_of_disjoint hdisj, hswap, Finset.offDiag_card] at hu
    have h20 : A.card * A.card - A.card ≤ 20 := by
      have : A.card ≤ 5 := hA5
      interval_cases A.card <;> decide
    omega
  have hVprod : V (diffProd A) ≤ ∏ ab ∈ pairs, V (ab.2 - ab.1) := by
    unfold diffProd
    exact V_prod_le pairs (fun ab => ab.2 - ab.1) (fun ab hab => by
      have := (mem_filter.mp hab).2; omega)
  calc
    (V (diffProd A)) ^ 5
        ≤ (∏ ab ∈ pairs, V (ab.2 - ab.1)) ^ 5 :=
      pow_le_pow_left₀ (Vpos _).le hVprod 5
    _ ≤ ∑ ab ∈ pairs, (V (ab.2 - ab.1)) ^ (5 * pairs.card) :=
      prod_pow_le_sum_pow pairs hne (fun ab => V (ab.2 - ab.1)) (fun _ _ => (Vpos _).le) 5
    _ ≤ ∑ ab ∈ pairs, W50 (ab.2 - ab.1) := by
      refine Finset.sum_le_sum fun ab _ => ?_
      exact pow_le_pow_right₀ (Vge _) (by omega)

lemma cluster5_bound {X H : ℕ} {t : ℝ} (hg : Good5 X H t) {A : Finset ℕ}
    (hA2 : 2 ≤ A.card) (hA5 : A.card ≤ 5) :
    ((cluster X A).card : ℝ) ≤
      (2 * K5 * nP X / (Real.log X) ^ (A.card - 1)) *
        ∑ ab ∈ (A ×ˢ A).filter (fun ab => ab.1 < ab.2), W50 (ab.2 - ab.1) := by
  have hcb := cluster_bound5 hg.s5 (by omega) hA5
  have hL := hg.lp
  have hLpow : (Real.log X) ^ A.card = (Real.log X) ^ (A.card - 1) * Real.log X := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega)]
  have hV5 := V5_diffProd_le_sum_W50 hA2 hA5
  have h1 : ((cluster X A).card : ℝ) * (Real.log X) ^ (A.card - 1) * Real.log X ≤
      (2 * K5 * nP X * ∑ ab ∈ (A ×ˢ A).filter (fun ab => ab.1 < ab.2), W50 (ab.2 - ab.1)) *
        Real.log X := by
    calc
      ((cluster X A).card : ℝ) * (Real.log X) ^ (A.card - 1) * Real.log X
          = ((cluster X A).card : ℝ) * (Real.log X) ^ A.card := by rw [hLpow, mul_assoc]
      _ ≤ K5 * X * (V (diffProd A)) ^ 5 := hcb
      _ ≤ K5 * (2 * nP X * Real.log X) *
            ∑ ab ∈ (A ×ˢ A).filter (fun ab => ab.1 < ab.2), W50 (ab.2 - ab.1) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hg.nl K5pos.le) hV5
          (pow_nonneg (Vpos _).le 5) (by have := K5pos; have := hg.npos; positivity)
      _ = (2 * K5 * nP X * ∑ ab ∈ (A ×ˢ A).filter (fun ab => ab.1 < ab.2), W50 (ab.2 - ab.1)) *
            Real.log X := by ring
  have h2 := le_of_mul_le_mul_right h1 hL
  rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos hL (A.card - 1))]
  exact h2

/-! ### 2. Multiples & CRT Cross-Difference Bounds -/

lemma V50_lcm_le {p r : ℕ} (hp : p.Prime) (hr : r.Prime) :
    (V (Nat.lcm p r)) ^ 50 ≤ (2 ^ 100 : ℝ) := by
  have hV : V (Nat.lcm p r) ≤ 4 := by
    by_cases hpr : p = r
    · subst hpr
      rw [Nat.lcm_self]
      linarith [V_prime_le hp]
    · have hcop : Nat.Coprime p r := (Nat.coprime_primes hp hr).mpr hpr
      rw [hcop.lcm_eq_mul]
      calc
        V (p * r) ≤ V p * V r := V_mul hp.pos hr.pos
        _ ≤ 2 * 2 := mul_le_mul (V_prime_le hp) (V_prime_le hr) (Vpos r).le (by norm_num)
        _ = 4 := by norm_num
  calc
    (V (Nat.lcm p r)) ^ 50 ≤ (4 : ℝ) ^ 50 := pow_le_pow_left₀ (Vpos _).le hV 50
    _ = ((2 : ℝ) ^ 2) ^ 50 := by norm_num
    _ = (2 ^ 100 : ℝ) := by rw [← pow_mul]

lemma Jd50_prime_le (H : ℕ) {p : ℕ} (hp : p.Prime) :
    ∑ h ∈ multSet H p, W50 h ≤ (2 ^ 100 : ℝ) * M50 * ((H : ℝ) / p) := by
  calc
    ∑ h ∈ multSet H p, W50 h ≤ (V p) ^ 50 * ((H : ℝ) / p * M50) := Jd50_mean H hp.pos
    _ ≤ (2 ^ 100 : ℝ) * ((H : ℝ) / p * M50) :=
      mul_le_mul_of_nonneg_right (V50_prime_le hp) (by have := M50_pos; positivity)
    _ = (2 ^ 100 : ℝ) * M50 * ((H : ℝ) / p) := by ring

lemma Jd50_lcm_le (H : ℕ) {p r : ℕ} (hp : p.Prime) (hr : r.Prime) :
    ∑ h ∈ multSet H (Nat.lcm p r), W50 h ≤
      (2 ^ 100 : ℝ) * M50 * ((H : ℝ) / (Nat.lcm p r : ℝ)) := by
  have hpos : 0 < Nat.lcm p r := Nat.lcm_pos hp.pos hr.pos
  calc
    ∑ h ∈ multSet H (Nat.lcm p r), W50 h
        ≤ (V (Nat.lcm p r)) ^ 50 * ((H : ℝ) / (Nat.lcm p r : ℝ) * M50) := Jd50_mean H hpos
    _ ≤ (2 ^ 100 : ℝ) * ((H : ℝ) / (Nat.lcm p r : ℝ) * M50) :=
      mul_le_mul_of_nonneg_right (V50_lcm_le hp hr) (by have := M50_pos; positivity)
    _ = (2 ^ 100 : ℝ) * M50 * ((H : ℝ) / (Nat.lcm p r : ℝ)) := by ring

lemma multSet_card_le_div (H d : ℕ) : ((multSet H d).card : ℝ) ≤ (H : ℝ) / d := by
  rw [multSet_card]
  exact Nat.cast_div_le

lemma sum_W50_diff_multSet (H d a : ℕ) (hd : 0 < d) (ha : d ∣ a) (haH : a ≤ H) :
    ∑ b ∈ multSet H d, (if a ≠ b then W50 (if a < b then b - a else a - b) else 0) ≤
      2 * (V d) ^ 50 * ((H : ℝ) / d * M50) := by
  have hsp : ∑ b ∈ multSet H d, (if a ≠ b then W50 (if a < b then b - a else a - b) else 0) =
      (∑ b ∈ (multSet H d).filter (fun b => a < b), W50 (b - a)) +
      (∑ b ∈ (multSet H d).filter (fun b => b < a), W50 (a - b)) := by
    rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rcases lt_trichotomy a b with hlt | rfl | hgt
    · rw [ite_eq_left hlt.ne, ite_eq_left hlt, ite_eq_left hlt,
        ite_eq_right (not_lt.mpr hlt.le), add_zero]
    · simp
    · rw [ite_eq_left hgt.ne', ite_eq_right (not_lt.mpr hgt.le),
        ite_eq_right (not_lt.mpr hgt.le), ite_eq_left hgt, zero_add]
  rw [hsp]
  have h1 : ∑ b ∈ (multSet H d).filter (fun b => a < b), W50 (b - a) ≤
      (V d) ^ 50 * ((H : ℝ) / d * M50) := by
    calc
      ∑ b ∈ (multSet H d).filter (fun b => a < b), W50 (b - a)
          = ∑ u ∈ ((multSet H d).filter (fun b => a < b)).image (fun b => b - a), W50 u := by
        symm
        refine Finset.sum_image fun b1 hb1 b2 hb2 hab => ?_
        have := (mem_filter.mp hb1).2
        have := (mem_filter.mp hb2).2
        omega
      _ ≤ ∑ u ∈ multSet H d, W50 u := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => (W50_pos _).le)
        intro u hu
        obtain ⟨b, hb, rfl⟩ := mem_image.mp hu
        obtain ⟨hbm, hlt⟩ := mem_filter.mp hb
        obtain ⟨hbI, hdb⟩ := mem_filter.mp hbm
        obtain ⟨_, hbH⟩ := mem_Ioc.mp hbI
        exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega, by omega⟩, Nat.dvd_sub hdb ha⟩
      _ ≤ (V d) ^ 50 * ((H : ℝ) / d * M50) := Jd50_mean H hd
  have h2 : ∑ b ∈ (multSet H d).filter (fun b => b < a), W50 (a - b) ≤
      (V d) ^ 50 * ((H : ℝ) / d * M50) := by
    calc
      ∑ b ∈ (multSet H d).filter (fun b => b < a), W50 (a - b)
          = ∑ u ∈ ((multSet H d).filter (fun b => b < a)).image (fun b => a - b), W50 u := by
        symm
        refine Finset.sum_image fun b1 hb1 b2 hb2 hab => ?_
        have := (mem_filter.mp hb1).2
        have := (mem_filter.mp hb2).2
        omega
      _ ≤ ∑ u ∈ multSet H d, W50 u := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => (W50_pos _).le)
        intro u hu
        obtain ⟨b, hb, rfl⟩ := mem_image.mp hu
        obtain ⟨hbm, hlt⟩ := mem_filter.mp hb
        obtain ⟨hbI, hdb⟩ := mem_filter.mp hbm
        obtain ⟨hb0, _⟩ := mem_Ioc.mp hbI
        exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega, by omega⟩, Nat.dvd_sub ha hdb⟩
      _ ≤ (V d) ^ 50 * ((H : ℝ) / d * M50) := Jd50_mean H hd
  linarith

lemma crt_diff_card_le {p r : ℕ} (hp : p.Prime) (hr : r.Prime) (hpr : p ≠ r) (H u : ℕ) :
    ((multSet H p ×ˢ multSet H r).filter (fun bc => bc.1 < bc.2 ∧ bc.2 - bc.1 = u)).card ≤
      H / (p * r) + 1 := by
  set S := (multSet H p ×ˢ multSet H r).filter (fun bc => bc.1 < bc.2 ∧ bc.2 - bc.1 = u)
  by_cases hne : S.Nonempty
  · have himg_ne : (S.image Prod.fst).Nonempty := hne.image Prod.fst
    set b0 := (S.image Prod.fst).min' himg_ne
    have hb0_mem : b0 ∈ S.image Prod.fst := Finset.min'_mem _ himg_ne
    obtain ⟨⟨b0', c0⟩, h0S, hb0_eq⟩ := mem_image.mp hb0_mem
    dsimp at hb0_eq
    have h0p : p ∣ b0 := hb0_eq ▸ (mem_filter.mp (mem_product.mp (mem_filter.mp h0S).1).1).2
    have h0r : r ∣ c0 := (mem_filter.mp (mem_product.mp (mem_filter.mp h0S).1).2).2
    have h0u : b0 < c0 ∧ c0 - b0 = u := hb0_eq ▸ (mem_filter.mp h0S).2
    have hcop : Nat.Coprime p r := (Nat.coprime_primes hp hr).mpr hpr
    have hdiv : ∀ x ∈ S, b0 ≤ x.1 ∧ p * r ∣ x.1 - b0 := by
      intro x hx
      have hle : b0 ≤ x.1 := Finset.min'_le _ x.1 (mem_image_of_mem Prod.fst hx)
      have hxp : p ∣ x.1 := (mem_filter.mp (mem_product.mp (mem_filter.mp hx).1).1).2
      have hxr : r ∣ x.2 := (mem_filter.mp (mem_product.mp (mem_filter.mp hx).1).2).2
      have hxu : x.1 < x.2 ∧ x.2 - x.1 = u := (mem_filter.mp hx).2
      have hdp : p ∣ x.1 - b0 := Nat.dvd_sub hxp h0p
      have hce : x.2 - c0 = x.1 - b0 := by omega
      have hdr : r ∣ x.1 - b0 := hce ▸ Nat.dvd_sub hxr h0r
      exact ⟨hle, hcop.mul_dvd_of_dvd_of_dvd hdp hdr⟩
    have hcard : S.card ≤ (Finset.range (H / (p * r) + 1)).card := by
      refine Finset.card_le_card_of_injOn (fun x => (x.1 - b0) / (p * r)) ?_ ?_
      · intro x hx
        have hxH : x.1 ≤ H := (mem_Ioc.mp (mem_filter.mp (mem_product.mp (mem_filter.mp hx).1).1).1).2
        have hle : (x.1 - b0) / (p * r) ≤ H / (p * r) :=
          Nat.div_le_div_right (by omega)
        dsimp only
        exact Finset.mem_coe.mpr (mem_range.mpr (Nat.lt_succ_of_le hle))
      · intro x hx y hy hxy
        dsimp only at hxy
        have hx1 := hdiv x hx
        have hy1 := hdiv y hy
        have hxu : x.1 < x.2 ∧ x.2 - x.1 = u := (mem_filter.mp hx).2
        have hyu : y.1 < y.2 ∧ y.2 - y.1 = u := (mem_filter.mp hy).2
        have hsub : x.1 - b0 = y.1 - b0 := by
          rw [← Nat.mul_div_cancel' hx1.2, ← Nat.mul_div_cancel' hy1.2, hxy]
        have hx1y1 : x.1 = y.1 := by omega
        have hx2y2 : x.2 = y.2 := by omega
        exact Prod.ext hx1y1 hx2y2
    simpa using hcard
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
    simp

lemma sum_cross_W50_lt_le {p r : ℕ} (hp : p.Prime) (hr : r.Prime) (hpr : p ≠ r) (H : ℕ) :
    ∑ b ∈ multSet H p, ∑ c ∈ multSet H r, (if b < c then W50 (c - b) else 0) ≤
      ((H : ℝ) / ((p : ℝ) * (r : ℝ)) + 1) * ((H : ℝ) * M50) := by
  have heq : ∑ b ∈ multSet H p, ∑ c ∈ multSet H r, (if b < c then W50 (c - b) else 0) =
      ∑ u ∈ Ioc 0 H,
        (((multSet H p ×ˢ multSet H r).filter
          (fun bc => bc.1 < bc.2 ∧ bc.2 - bc.1 = u)).card : ℝ) * W50 u := by
    rw [← Finset.sum_product']
    have hsplit : ∀ bc ∈ multSet H p ×ˢ multSet H r,
        (if bc.1 < bc.2 then W50 (bc.2 - bc.1) else 0) =
          ∑ u ∈ Ioc 0 H, if bc.1 < bc.2 ∧ bc.2 - bc.1 = u then W50 u else 0 := by
      intro bc hbc
      by_cases hlt : bc.1 < bc.2
      · rw [ite_eq_left hlt]
        have hmem : bc.2 - bc.1 ∈ Ioc 0 H := by
          have hcH := (mem_Ioc.mp (mem_filter.mp (mem_product.mp hbc).2).1).2
          exact mem_Ioc.mpr ⟨by omega, by omega⟩
        rw [Finset.sum_eq_single (bc.2 - bc.1)]
        · rw [ite_eq_left ⟨hlt, rfl⟩]
        · intro u _ hne; rw [ite_eq_right (fun h => hne h.2.symm)]
        · intro h; exact absurd hmem h
      · rw [ite_eq_right hlt]
        exact (Finset.sum_eq_zero fun u _ => ite_eq_right (fun h => hlt h.1)).symm
    rw [Finset.sum_congr rfl hsplit, Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  rw [heq]
  calc
    ∑ u ∈ Ioc 0 H,
        (((multSet H p ×ˢ multSet H r).filter
          (fun bc => bc.1 < bc.2 ∧ bc.2 - bc.1 = u)).card : ℝ) * W50 u
        ≤ ∑ u ∈ Ioc 0 H, ((H : ℝ) / ((p : ℝ) * (r : ℝ)) + 1) * W50 u := by
      refine Finset.sum_le_sum fun u _ => ?_
      refine mul_le_mul_of_nonneg_right ?_ (W50_pos u).le
      have hc : (((multSet H p ×ˢ multSet H r).filter
          (fun bc => bc.1 < bc.2 ∧ bc.2 - bc.1 = u)).card : ℝ) ≤
          ((H / (p * r) : ℕ) : ℝ) + 1 := by
        exact_mod_cast crt_diff_card_le hp hr hpr H u
      have hdiv : ((H / (p * r) : ℕ) : ℝ) ≤ (H : ℝ) / ((p : ℝ) * (r : ℝ)) := by
        simpa [Nat.cast_mul] using (Nat.cast_div_le (m := H) (n := p * r) (α := ℝ))
      linarith
    _ = ((H : ℝ) / ((p : ℝ) * (r : ℝ)) + 1) * ∑ u ∈ Ioc 0 H, W50 u := by rw [← Finset.mul_sum]
    _ ≤ ((H : ℝ) / ((p : ℝ) * (r : ℝ)) + 1) * ((H : ℝ) * M50) :=
      mul_le_mul_of_nonneg_left (W50_mean H) (by positivity)

lemma sum_cross_W50_ne_le {p r : ℕ} (hp : p.Prime) (hr : r.Prime) (hpr : p ≠ r) (H : ℕ) :
    ∑ b ∈ multSet H p, ∑ c ∈ multSet H r,
        (if b ≠ c then W50 (if b < c then c - b else b - c) else 0) ≤
      2 * ((H : ℝ) / ((p : ℝ) * (r : ℝ)) + 1) * ((H : ℝ) * M50) := by
  have hsp : ∑ b ∈ multSet H p, ∑ c ∈ multSet H r,
        (if b ≠ c then W50 (if b < c then c - b else b - c) else 0) =
      (∑ b ∈ multSet H p, ∑ c ∈ multSet H r, if b < c then W50 (c - b) else 0) +
      (∑ c ∈ multSet H r, ∑ b ∈ multSet H p, if c < b then W50 (b - c) else 0) := by
    rw [Finset.sum_comm (s := multSet H r), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    rcases lt_trichotomy b c with hlt | rfl | hgt
    · rw [ite_eq_left hlt.ne, ite_eq_left hlt, ite_eq_left hlt,
        ite_eq_right (not_lt.mpr hlt.le), add_zero]
    · simp
    · rw [ite_eq_left hgt.ne', ite_eq_right (not_lt.mpr hgt.le),
        ite_eq_right (not_lt.mpr hgt.le), ite_eq_left hgt, zero_add]
  rw [hsp]
  have h1 := sum_cross_W50_lt_le hp hr hpr H
  have h2 := sum_cross_W50_lt_le hr hp (Ne.symm hpr) H
  have hcomm : (r : ℝ) * (p : ℝ) = (p : ℝ) * (r : ℝ) := mul_comm _ _
  rw [hcomm] at h2
  linarith

lemma sum_inv_sq_Iset (H : ℕ) : ∑ p ∈ Iset H, 1 / (p : ℝ) ^ 2 ≤ Z2 :=
  (Real.summable_one_div_nat_pow.mpr Nat.one_lt_two).sum_le_tsum (Iset H) (fun _ _ => by positivity)

/-! ### 3. Expanding `∑ q, (E_ub q)^2` and Splitting by Cluster Size 3, 4, 5 -/

lemma E_ub_eq_sum_primes (X H q : ℕ) :
    E_ub X H q = ∑ p ∈ Iset H, ∑ h ∈ multSet H p, ∑ k ∈ (multSet H p).filter (fun k => h < k),
      if q ∈ hit X h ∩ hit X k then (1 : ℝ) else 0 := by
  unfold E_ub
  have hinner : ∀ h ∈ Ioc 0 H, ∀ k ∈ (Ioc 0 H).filter (fun k => h < k),
      (if q ∈ hit X h ∩ hit X k then omegaI H (Nat.gcd h k) else 0) =
        ∑ p ∈ Iset H, if p ∣ h ∧ p ∣ k then (if q ∈ hit X h ∩ hit X k then (1 : ℝ) else 0) else 0 := by
    intro h _ k _
    by_cases hq : q ∈ hit X h ∩ hit X k
    · rw [ite_eq_left hq]
      simp_rw [ite_eq_left hq, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      unfold omegaI
      congr 2
      ext p
      simp [Nat.dvd_gcd_iff]
    · simp [hq]
  calc
    ∑ h ∈ Ioc 0 H, ∑ k ∈ (Ioc 0 H).filter (fun k => h < k),
        (if q ∈ hit X h ∩ hit X k then omegaI H (Nat.gcd h k) else 0)
        = ∑ h ∈ Ioc 0 H, ∑ k ∈ (Ioc 0 H).filter (fun k => h < k),
            ∑ p ∈ Iset H, if p ∣ h ∧ p ∣ k then
              (if q ∈ hit X h ∩ hit X k then (1 : ℝ) else 0) else 0 :=
      Finset.sum_congr rfl fun h hh => Finset.sum_congr rfl fun k hk => hinner h hh k hk
    _ = ∑ p ∈ Iset H, ∑ h ∈ Ioc 0 H, ∑ k ∈ (Ioc 0 H).filter (fun k => h < k),
          if p ∣ h ∧ p ∣ k then (if q ∈ hit X h ∩ hit X k then (1 : ℝ) else 0) else 0 := by
      trans ∑ h ∈ Ioc 0 H, ∑ p ∈ Iset H, ∑ k ∈ (Ioc 0 H).filter (fun k => h < k),
          if p ∣ h ∧ p ∣ k then (if q ∈ hit X h ∩ hit X k then (1 : ℝ) else 0) else 0
      · exact Finset.sum_congr rfl fun h _ => Finset.sum_comm
      · exact Finset.sum_comm
    _ = ∑ p ∈ Iset H, ∑ h ∈ multSet H p, ∑ k ∈ (multSet H p).filter (fun k => h < k),
          if q ∈ hit X h ∩ hit X k then (1 : ℝ) else 0 := by
      refine Finset.sum_congr rfl fun p _ => ?_
      unfold multSet
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun h _ => ?_
      by_cases hph : p ∣ h
      · rw [ite_eq_left hph]
        have hfilt : ((Ioc 0 H).filter (fun k => p ∣ k)).filter (fun k => h < k) =
            ((Ioc 0 H).filter (fun k => h < k)).filter (fun k => p ∣ k) := by
          ext k; simp only [mem_filter]; tauto
        conv_rhs => rw [hfilt, Finset.sum_filter]
        refine Finset.sum_congr rfl fun k _ => by simp [hph]
      · rw [ite_eq_right hph]
        exact Finset.sum_eq_zero fun k _ => by simp [hph]

lemma hit_inter_eq_cluster5 (X h1 k1 h2 k2 : ℕ) :
    (hit X h1 ∩ hit X k1) ∩ (hit X h2 ∩ hit X k2) = cluster X {0, h1, k1, h2, k2} := by
  ext q
  simp only [mem_inter, hit, cluster, mem_filter, forall_mem_insert, mem_singleton, forall_eq]
  tauto

lemma sum_insert_le_add {α : Type*} [DecidableEq α] (a : α) (s : Finset α)
    (f : α → ℝ) (hf : 0 ≤ f a) :
    ∑ x ∈ insert a s, f x ≤ f a + ∑ x ∈ s, f x := by
  by_cases ha : a ∈ s
  · rw [Finset.insert_eq_of_mem ha]; linarith
  · rw [Finset.sum_insert ha]

private lemma sum_toFinset_le {α : Type*} [DecidableEq α] (l : List α) (f : α → ℝ)
    (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ l.toFinset, f x ≤ (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.toFinset_cons, List.map_cons, List.sum_cons]
    exact (sum_insert_le_add a t.toFinset f (hf a)).trans (add_le_add le_rfl ih)

lemma sum_E_ub_sq_eq (X H : ℕ) :
    ∑ q ∈ Pset X, (E_ub X H q) ^ 2 =
      ∑ p ∈ Iset H, ∑ r ∈ Iset H,
        ∑ h1 ∈ multSet H p, ∑ k1 ∈ (multSet H p).filter (fun k => h1 < k),
          ∑ h2 ∈ multSet H r, ∑ k2 ∈ (multSet H r).filter (fun k => h2 < k),
            ((cluster X {0, h1, k1, h2, k2}).card : ℝ) := by
  have hsq' : ∀ q ∈ Pset X, (E_ub X H q) ^ 2 =
      ∑ p ∈ Iset H, ∑ r ∈ Iset H,
        ∑ h1 ∈ multSet H p, ∑ k1 ∈ (multSet H p).filter (fun k => h1 < k),
          ∑ h2 ∈ multSet H r, ∑ k2 ∈ (multSet H r).filter (fun k => h2 < k),
            if q ∈ cluster X {0, h1, k1, h2, k2} then (1 : ℝ) else 0 := by
    intro q _
    rw [E_ub_eq_sum_primes, sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun h1 _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k1 _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun h2 _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k2 _ => ?_
    rw [← hit_inter_eq_cluster5]
    by_cases h1q : q ∈ hit X h1 ∩ hit X k1 <;> by_cases h2q : q ∈ hit X h2 ∩ hit X k2
    · rw [ite_eq_left h1q, ite_eq_left h2q, ite_eq_left (mem_inter.mpr ⟨h1q, h2q⟩), mul_one]
    · rw [ite_eq_left h1q, ite_eq_right h2q, ite_eq_right (fun h => h2q (mem_inter.mp h).2), mul_zero]
    · rw [ite_eq_right h1q, ite_eq_left h2q, ite_eq_right (fun h => h1q (mem_inter.mp h).1), zero_mul]
    · rw [ite_eq_right h1q, ite_eq_right h2q, ite_eq_right (fun h => h1q (mem_inter.mp h).1), mul_zero]
  rw [Finset.sum_congr rfl hsq']
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun h1 _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k1 _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun h2 _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k2 _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  congr 2
  ext q
  simp only [mem_filter, cluster, Pset, mem_insert, mem_singleton, forall_eq_or_imp, forall_eq,
    Nat.sub_zero]
  tauto

/-! ### 4. Case 3 (`h1 = h2 ∧ k1 = k2`), Case 4 (`card = 4`), Case 5 (`card = 5`) -/

private lemma sum_side_W50_le (H d : ℕ)
    (hJd : ∑ h ∈ multSet H d, W50 h ≤ (2 ^ 100 : ℝ) * M50 * ((H : ℝ) / d)) :
    ∑ h ∈ multSet H d, ∑ k ∈ (multSet H d).filter (fun k => h < k),
      (W50 h + W50 k + W50 (k - h)) ≤
    3 * 2 ^ 100 * M50 * (H : ℝ) ^ 2 / (d : ℝ) ^ 2 := by
  have hcard_d := multSet_card_le_div H d
  have hA : ∑ h ∈ multSet H d, ∑ _k ∈ (multSet H d).filter (fun k => h < k), W50 h ≤
      2 ^ 100 * M50 * (H : ℝ) ^ 2 / (d : ℝ) ^ 2 := by
    calc
      ∑ h ∈ multSet H d, ∑ _k ∈ (multSet H d).filter (fun k => h < k), W50 h
          ≤ ∑ h ∈ multSet H d, ((multSet H d).card : ℝ) * W50 h := by
        refine Finset.sum_le_sum fun h _ => ?_
        rw [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_filter_le _ _) (W50_pos h).le
      _ = ((multSet H d).card : ℝ) * ∑ h ∈ multSet H d, W50 h := by rw [← Finset.mul_sum]
      _ ≤ ((H : ℝ) / d) * ((2 ^ 100 : ℝ) * M50 * ((H : ℝ) / d)) :=
        mul_le_mul hcard_d hJd (Finset.sum_nonneg fun _ _ => (W50_pos _).le) (by positivity)
      _ = 2 ^ 100 * M50 * (H : ℝ) ^ 2 / (d : ℝ) ^ 2 := by ring
  have hB : ∑ h ∈ multSet H d, ∑ k ∈ (multSet H d).filter (fun k => h < k), W50 k ≤
      2 ^ 100 * M50 * (H : ℝ) ^ 2 / (d : ℝ) ^ 2 := by
    calc
      ∑ h ∈ multSet H d, ∑ k ∈ (multSet H d).filter (fun k => h < k), W50 k
          ≤ ∑ _h ∈ multSet H d, ∑ k ∈ multSet H d, W50 k :=
        Finset.sum_le_sum fun _ _ =>
          Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => (W50_pos _).le)
      _ = ((multSet H d).card : ℝ) * ∑ k ∈ multSet H d, W50 k := by
        rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((H : ℝ) / d) * ((2 ^ 100 : ℝ) * M50 * ((H : ℝ) / d)) :=
        mul_le_mul hcard_d hJd (Finset.sum_nonneg fun _ _ => (W50_pos _).le) (by positivity)
      _ = 2 ^ 100 * M50 * (H : ℝ) ^ 2 / (d : ℝ) ^ 2 := by ring
  have hC : ∑ h ∈ multSet H d, ∑ k ∈ (multSet H d).filter (fun k => h < k), W50 (k - h) ≤
      2 ^ 100 * M50 * (H : ℝ) ^ 2 / (d : ℝ) ^ 2 := by
    calc
      ∑ h ∈ multSet H d, ∑ k ∈ (multSet H d).filter (fun k => h < k), W50 (k - h)
          ≤ ∑ _h ∈ multSet H d, ∑ u ∈ multSet H d, W50 u := by
        refine Finset.sum_le_sum fun h hh => ?_
        have hdh : d ∣ h := (mem_filter.mp hh).2
        calc
          ∑ k ∈ (multSet H d).filter (fun k => h < k), W50 (k - h)
              = ∑ u ∈ ((multSet H d).filter (fun k => h < k)).image (fun k => k - h), W50 u := by
            symm
            refine Finset.sum_image fun a ha b hb hab => ?_
            have := (mem_filter.mp ha).2; have := (mem_filter.mp hb).2; omega
          _ ≤ ∑ u ∈ multSet H d, W50 u := by
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => (W50_pos _).le)
            intro u hu
            obtain ⟨k, hk, rfl⟩ := mem_image.mp hu
            obtain ⟨hkm, hlt⟩ := mem_filter.mp hk
            obtain ⟨hkI, hdk⟩ := mem_filter.mp hkm
            exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega, by have := (mem_Ioc.mp hkI).2; omega⟩,
              Nat.dvd_sub hdk hdh⟩
      _ = ((multSet H d).card : ℝ) * ∑ u ∈ multSet H d, W50 u := by
        rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((H : ℝ) / d) * ((2 ^ 100 : ℝ) * M50 * ((H : ℝ) / d)) :=
        mul_le_mul hcard_d hJd (Finset.sum_nonneg fun _ _ => (W50_pos _).le) (by positivity)
      _ = 2 ^ 100 * M50 * (H : ℝ) ^ 2 / (d : ℝ) ^ 2 := by ring
  calc
    ∑ h ∈ multSet H d, ∑ k ∈ (multSet H d).filter (fun k => h < k),
        (W50 h + W50 k + W50 (k - h))
        = (∑ h ∈ multSet H d, ∑ _k ∈ (multSet H d).filter (fun k => h < k), W50 h) +
          (∑ h ∈ multSet H d, ∑ k ∈ (multSet H d).filter (fun k => h < k), W50 k) +
          (∑ h ∈ multSet H d, ∑ k ∈ (multSet H d).filter (fun k => h < k), W50 (k - h)) := by
      simp_rw [Finset.sum_add_distrib]
    _ ≤ 2 ^ 100 * M50 * (H : ℝ) ^ 2 / (d : ℝ) ^ 2 +
        2 ^ 100 * M50 * (H : ℝ) ^ 2 / (d : ℝ) ^ 2 +
        2 ^ 100 * M50 * (H : ℝ) ^ 2 / (d : ℝ) ^ 2 := add_le_add (add_le_add hA hB) hC
    _ = 3 * 2 ^ 100 * M50 * (H : ℝ) ^ 2 / (d : ℝ) ^ 2 := by ring

lemma case3_bound {X H : ℕ} {t : ℝ} (hg : Good5 X H t) :
    ∑ p ∈ Iset H, ∑ r ∈ Iset H,
      ∑ h1 ∈ multSet H p, ∑ k1 ∈ (multSet H p).filter (fun k => h1 < k),
        ∑ h2 ∈ multSet H r, ∑ k2 ∈ (multSet H r).filter (fun k => h2 < k),
          (if h1 = h2 ∧ k1 = k2 then ((cluster X {0, h1, k1, h2, k2}).card : ℝ) else 0) ≤
      6 * 2 ^ 100 * K5 * M50 * (Z2 + Z2 ^ 2) * t ^ 2 * nP X := by
  have hpr_bd : ∀ p ∈ Iset H, ∀ r ∈ Iset H,
      ∑ h1 ∈ multSet H p, ∑ k1 ∈ (multSet H p).filter (fun k => h1 < k),
        ∑ h2 ∈ multSet H r, ∑ k2 ∈ (multSet H r).filter (fun k => h2 < k),
          (if h1 = h2 ∧ k1 = k2 then ((cluster X {0, h1, k1, h2, k2}).card : ℝ) else 0) ≤
        (2 * K5 * nP X / (Real.log X) ^ 2) *
          (3 * 2 ^ 100 * M50 * (H : ℝ) ^ 2 / (Nat.lcm p r : ℝ) ^ 2) := by
    intro p hp r hr
    have hp' := (mem_Iset.mp hp).2.2
    have hr' := (mem_Iset.mp hr).2.2
    set d := Nat.lcm p r
    have hcollapse :
        ∑ h1 ∈ multSet H p, ∑ k1 ∈ (multSet H p).filter (fun k => h1 < k),
          ∑ h2 ∈ multSet H r, ∑ k2 ∈ (multSet H r).filter (fun k => h2 < k),
            (if h1 = h2 ∧ k1 = k2 then ((cluster X {0, h1, k1, h2, k2}).card : ℝ) else 0) =
        ∑ h ∈ multSet H d, ∑ k ∈ (multSet H d).filter (fun k => h < k),
          ((cluster X {0, h, k}).card : ℝ) := by
      have hsub_d : ∀ x, x ∈ multSet H d ↔ x ∈ multSet H p ∧ x ∈ multSet H r := by
        intro x; simp only [multSet, mem_filter, d, Nat.lcm_dvd_iff]; tauto
      have hstep : ∀ h1 ∈ multSet H p, ∀ k1 ∈ (multSet H p).filter (fun k => h1 < k),
          (∑ h2 ∈ multSet H r, ∑ k2 ∈ (multSet H r).filter (fun k => h2 < k),
            if h1 = h2 ∧ k1 = k2 then ((cluster X {0, h1, k1, h2, k2}).card : ℝ) else 0) =
          if h1 ∈ multSet H r ∧ k1 ∈ multSet H r then ((cluster X {0, h1, k1}).card : ℝ) else 0 := by
        intro h1 _ k1 hk1
        have hlt := (mem_filter.mp hk1).2
        by_cases hm : h1 ∈ multSet H r ∧ k1 ∈ multSet H r
        · rw [ite_eq_left hm, Finset.sum_eq_single h1]
          · rw [Finset.sum_eq_single k1]
            · rw [ite_eq_left ⟨rfl, rfl⟩]
              congr 3; ext x; simp
            · intro k2 _ hne; rw [ite_eq_right (fun h => hne h.2.symm)]
            · intro h; exact absurd (mem_filter.mpr ⟨hm.2, hlt⟩) h
          · intro h2 _ hne
            exact Finset.sum_eq_zero fun k2 _ => ite_eq_right (fun h => hne h.1.symm)
          · intro h; exact absurd hm.1 h
        · rw [ite_eq_right hm]
          refine Finset.sum_eq_zero fun h2 hh2 => Finset.sum_eq_zero fun k2 hk2 => ?_
          rw [ite_eq_right]
          rintro ⟨rfl, rfl⟩
          exact hm ⟨hh2, (mem_filter.mp hk2).1⟩
      rw [Finset.sum_congr rfl fun h1 hh1 => Finset.sum_congr rfl fun k1 hk1 => hstep h1 hh1 k1 hk1]
      have h1 : multSet H d = (multSet H p).filter (fun h => h ∈ multSet H r) := by
        ext x; rw [hsub_d, mem_filter]
      rw [h1, Finset.sum_filter]
      refine Finset.sum_congr rfl fun h1 hh1 => ?_
      by_cases hr1 : h1 ∈ multSet H r
      · rw [ite_eq_left hr1]
        have h2 : ((multSet H p).filter (fun k => k ∈ multSet H r)).filter (fun k => h1 < k) =
            ((multSet H p).filter (fun k => h1 < k)).filter (fun k => k ∈ multSet H r) := by
          ext k; simp only [mem_filter]; tauto
        conv_rhs => rw [h2, Finset.sum_filter]
        refine Finset.sum_congr rfl fun k1 _ => by simp [hr1]
      · rw [ite_eq_right hr1]
        exact Finset.sum_eq_zero fun k1 _ => by simp [hr1]
    rw [hcollapse]
    have hcl : ∀ h ∈ multSet H d, ∀ k ∈ (multSet H d).filter (fun k => h < k),
        ((cluster X {0, h, k}).card : ℝ) ≤
          (2 * K5 * nP X / (Real.log X) ^ 2) * (W50 h + W50 k + W50 (k - h)) := by
      intro h hh k hk
      have hh0 : 0 < h := (mem_Ioc.mp (mem_filter.mp hh).1).1
      have hlt : h < k := (mem_filter.mp hk).2
      have hcard : ({0, h, k} : Finset ℕ).card = 3 := by
        rw [card_insert_of_notMem (by simp; omega), card_pair (by omega)]
      have hcb := cluster5_bound hg (A := {0, h, k}) (by omega) (by omega)
      rw [hcard] at hcb
      have hpairs : (({0, h, k} : Finset ℕ) ×ˢ {0, h, k}).filter (fun ab => ab.1 < ab.2) =
          {(0, h), (0, k), (h, k)} := by
        ext ⟨a, b⟩
        simp only [mem_filter, mem_product, mem_insert, mem_singleton, Prod.mk.injEq]
        omega
      rw [hpairs, sum_insert (by simp; omega), sum_insert (by simp; omega), sum_singleton] at hcb
      simpa [Nat.sub_zero, add_assoc] using hcb
    have hWsum := sum_side_W50_le H d (Jd50_lcm_le H hp' hr')
    calc
      ∑ h ∈ multSet H d, ∑ k ∈ (multSet H d).filter (fun k => h < k),
          ((cluster X {0, h, k}).card : ℝ)
          ≤ ∑ h ∈ multSet H d, ∑ k ∈ (multSet H d).filter (fun k => h < k),
              (2 * K5 * nP X / (Real.log X) ^ 2) * (W50 h + W50 k + W50 (k - h)) :=
        Finset.sum_le_sum fun h hh => Finset.sum_le_sum fun k hk => hcl h hh k hk
      _ = (2 * K5 * nP X / (Real.log X) ^ 2) *
          ∑ h ∈ multSet H d, ∑ k ∈ (multSet H d).filter (fun k => h < k),
            (W50 h + W50 k + W50 (k - h)) := by
        simp_rw [← Finset.mul_sum]
      _ ≤ (2 * K5 * nP X / (Real.log X) ^ 2) *
          (3 * 2 ^ 100 * M50 * (H : ℝ) ^ 2 / (d : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left hWsum (by have := K5pos; have := hg.npos; have := hg.lp; positivity)
  have hlcm_sum : ∑ p ∈ Iset H, ∑ r ∈ Iset H, (1 : ℝ) / (Nat.lcm p r : ℝ) ^ 2 ≤ Z2 + Z2 ^ 2 := by
    have hpt : ∀ p ∈ Iset H, ∀ r ∈ Iset H,
        (1 : ℝ) / (Nat.lcm p r : ℝ) ^ 2 ≤
          (if p = r then 1 / (p : ℝ) ^ 2 else 0) + 1 / ((p : ℝ) ^ 2 * (r : ℝ) ^ 2) := by
      intro p hp r hr
      by_cases hpr : p = r
      · subst hpr
        rw [Nat.lcm_self, ite_eq_left rfl]
        have : 0 ≤ 1 / ((p : ℝ) ^ 2 * (p : ℝ) ^ 2) := by positivity
        linarith
      · rw [ite_eq_right hpr, zero_add]
        have hcop := (Nat.coprime_primes (mem_Iset.mp hp).2.2 (mem_Iset.mp hr).2.2).mpr hpr
        rw [hcop.lcm_eq_mul, Nat.cast_mul, mul_pow]
    calc
      ∑ p ∈ Iset H, ∑ r ∈ Iset H, (1 : ℝ) / (Nat.lcm p r : ℝ) ^ 2
          ≤ ∑ p ∈ Iset H, ∑ r ∈ Iset H,
              ((if p = r then 1 / (p : ℝ) ^ 2 else 0) + 1 / ((p : ℝ) ^ 2 * (r : ℝ) ^ 2)) :=
        Finset.sum_le_sum fun p hp => Finset.sum_le_sum fun r hr => hpt p hp r hr
      _ = (∑ p ∈ Iset H, 1 / (p : ℝ) ^ 2) + (∑ p ∈ Iset H, 1 / (p : ℝ) ^ 2) ^ 2 := by
        simp_rw [Finset.sum_add_distrib]
        congr 1
        · refine Finset.sum_congr rfl fun p hp => ?_
          rw [Finset.sum_eq_single p]
          · rw [ite_eq_left rfl]
          · intro r _ hne; rw [ite_eq_right hne.symm]
          · intro h; exact absurd hp h
        · rw [sq, Finset.sum_mul_sum]
          refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun r _ => by ring
      _ ≤ Z2 + Z2 ^ 2 := add_le_add
        (sum_inv_sq_Iset H)
          (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity) (sum_inv_sq_Iset H) 2)
  calc
    ∑ p ∈ Iset H, ∑ r ∈ Iset H,
        ∑ h1 ∈ multSet H p, ∑ k1 ∈ (multSet H p).filter (fun k => h1 < k),
          ∑ h2 ∈ multSet H r, ∑ k2 ∈ (multSet H r).filter (fun k => h2 < k),
            (if h1 = h2 ∧ k1 = k2 then ((cluster X {0, h1, k1, h2, k2}).card : ℝ) else 0)
        ≤ ∑ p ∈ Iset H, ∑ r ∈ Iset H,
            (2 * K5 * nP X / (Real.log X) ^ 2) *
              (3 * 2 ^ 100 * M50 * (H : ℝ) ^ 2 / (Nat.lcm p r : ℝ) ^ 2) :=
      Finset.sum_le_sum fun p hp => Finset.sum_le_sum fun r hr => hpr_bd p hp r hr
    _ = (6 * 2 ^ 100 * K5 * M50 * nP X) * ((H : ℝ) / Real.log X) ^ 2 *
        (∑ p ∈ Iset H, ∑ r ∈ Iset H, (1 : ℝ) / (Nat.lcm p r : ℝ) ^ 2) := by
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun r _ => by ring
    _ ≤ (6 * 2 ^ 100 * K5 * M50 * nP X) * t ^ 2 * (Z2 + Z2 ^ 2) := by
      have hHt : ((H : ℝ) / Real.log X) ^ 2 ≤ t ^ 2 :=
        pow_le_pow_left₀ (by have := hg.lp; positivity) ((div_le_iff₀ hg.lp).mpr hg.hle) 2
      have hnn : 0 ≤ 6 * 2 ^ 100 * K5 * M50 * nP X := by
        have := K5pos; have := M50_pos; have := hg.npos; positivity
      exact mul_le_mul (mul_le_mul_of_nonneg_left hHt hnn) hlcm_sum
        (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity)
        (mul_nonneg hnn (sq_nonneg t))
    _ = 6 * 2 ^ 100 * K5 * M50 * (Z2 + Z2 ^ 2) * t ^ 2 * nP X := by ring

lemma case4_triple_sum_le {H p r : ℕ} (hp : p.Prime) (hr : r.Prime) :
    ∑ a ∈ multSet H (Nat.lcm p r), ∑ b ∈ multSet H p, ∑ c ∈ multSet H r,
        (if a ≠ b ∧ a ≠ c ∧ b ≠ c then W4 a b c else 0) ≤
      11 * 2 ^ 100 * M50 * (H : ℝ) ^ 3 / ((p : ℝ) * (r : ℝ) * (Nat.lcm p r : ℝ)) := by
  set d := Nat.lcm p r
  by_cases hempty : (multSet H d).card = 0
  · rw [Finset.card_eq_zero.mp hempty, Finset.sum_empty]
    have := M50_pos; positivity
  · have hd_le_H : d ≤ H := by
      obtain ⟨a, ha⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hempty)
      obtain ⟨haI, hda⟩ := mem_filter.mp ha
      obtain ⟨ha0, haH⟩ := mem_Ioc.mp haI
      exact (Nat.le_of_dvd ha0 hda).trans haH
    have hcard_d := multSet_card_le_div H d
    have hcard_p := multSet_card_le_div H p
    have hcard_r := multSet_card_le_div H r
    have hJd := Jd50_lcm_le H hp hr
    have hJp := Jd50_prime_le H hp
    have hJr := Jd50_prime_le H hr
    have hnn_W : ∀ x, 0 ≤ W50 x := fun x => (W50_pos x).le
    have hstep1 :
        ∑ a ∈ multSet H d, ∑ b ∈ multSet H p, ∑ c ∈ multSet H r,
          (if a ≠ b ∧ a ≠ c ∧ b ≠ c then W4 a b c else 0) ≤
        (∑ a ∈ multSet H d, ∑ _b ∈ multSet H p, ∑ _c ∈ multSet H r, W50 a) +
        (∑ _a ∈ multSet H d, ∑ b ∈ multSet H p, ∑ _c ∈ multSet H r, W50 b) +
        (∑ _a ∈ multSet H d, ∑ _b ∈ multSet H p, ∑ c ∈ multSet H r, W50 c) +
        (∑ a ∈ multSet H d, ∑ _c ∈ multSet H r, ∑ b ∈ multSet H p,
          if a ≠ b then W50 (if a < b then b - a else a - b) else 0) +
        (∑ a ∈ multSet H d, ∑ _b ∈ multSet H p, ∑ c ∈ multSet H r,
          if a ≠ c then W50 (if a < c then c - a else a - c) else 0) +
        (∑ _a ∈ multSet H d, ∑ b ∈ multSet H p, ∑ c ∈ multSet H r,
          if b ≠ c then W50 (if b < c then c - b else b - c) else 0) := by
      have hswap_ab :
          (∑ a ∈ multSet H d, ∑ _c ∈ multSet H r, ∑ b ∈ multSet H p,
            if a ≠ b then W50 (if a < b then b - a else a - b) else 0) =
          ∑ a ∈ multSet H d, ∑ b ∈ multSet H p, ∑ _c ∈ multSet H r,
            if a ≠ b then W50 (if a < b then b - a else a - b) else 0 :=
        Finset.sum_congr rfl fun a _ => Finset.sum_comm
      rw [hswap_ab]
      simp_rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun c _ => ?_
      by_cases h : a ≠ b ∧ a ≠ c ∧ b ≠ c
      · rw [ite_eq_left h, ite_eq_left h.1, ite_eq_left h.2.1, ite_eq_left h.2.2]
        unfold W4; exact le_rfl
      · rw [ite_eq_right h]
        have := hnn_W a; have := hnn_W b; have := hnn_W c
        have := ite_nonneg (P := a ≠ b) (hnn_W (if a < b then b - a else a - b))
        have := ite_nonneg (P := a ≠ c) (hnn_W (if a < c then c - a else a - c))
        have := ite_nonneg (P := b ≠ c) (hnn_W (if b < c then c - b else b - c))
        linarith
    have hA : ∑ a ∈ multSet H d, ∑ _b ∈ multSet H p, ∑ _c ∈ multSet H r, W50 a ≤
        2 ^ 100 * M50 * (H : ℝ) ^ 3 / ((p : ℝ) * (r : ℝ) * (d : ℝ)) := by
      simp_rw [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
      have hM := M50_pos
      calc
        ((multSet H p).card : ℝ) * (((multSet H r).card : ℝ) * ∑ a ∈ multSet H d, W50 a)
            ≤ ((H : ℝ) / p) * (((H : ℝ) / r) * ((2 ^ 100 : ℝ) * M50 * ((H : ℝ) / d))) :=
          mul_le_mul hcard_p
            (mul_le_mul hcard_r hJd (Finset.sum_nonneg fun _ _ => hnn_W _) (by positivity))
            (mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun _ _ => hnn_W _)) (by positivity)
        _ = 2 ^ 100 * M50 * (H : ℝ) ^ 3 / ((p : ℝ) * (r : ℝ) * (d : ℝ)) := by ring
    have hB : ∑ _a ∈ multSet H d, ∑ b ∈ multSet H p, ∑ _c ∈ multSet H r, W50 b ≤
        2 ^ 100 * M50 * (H : ℝ) ^ 3 / ((p : ℝ) * (r : ℝ) * (d : ℝ)) := by
      simp_rw [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
      have hM := M50_pos
      calc
        ((multSet H d).card : ℝ) * (((multSet H r).card : ℝ) * ∑ b ∈ multSet H p, W50 b)
            ≤ ((H : ℝ) / d) * (((H : ℝ) / r) * ((2 ^ 100 : ℝ) * M50 * ((H : ℝ) / p))) :=
          mul_le_mul hcard_d
            (mul_le_mul hcard_r hJp (Finset.sum_nonneg fun _ _ => hnn_W _) (by positivity))
            (mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun _ _ => hnn_W _)) (by positivity)
        _ = 2 ^ 100 * M50 * (H : ℝ) ^ 3 / ((p : ℝ) * (r : ℝ) * (d : ℝ)) := by ring
    have hC : ∑ _a ∈ multSet H d, ∑ _b ∈ multSet H p, ∑ c ∈ multSet H r, W50 c ≤
        2 ^ 100 * M50 * (H : ℝ) ^ 3 / ((p : ℝ) * (r : ℝ) * (d : ℝ)) := by
      simp_rw [Finset.sum_const, nsmul_eq_mul]
      have hM := M50_pos
      calc
        ((multSet H d).card : ℝ) * (((multSet H p).card : ℝ) * ∑ c ∈ multSet H r, W50 c)
            ≤ ((H : ℝ) / d) * (((H : ℝ) / p) * ((2 ^ 100 : ℝ) * M50 * ((H : ℝ) / r))) :=
          mul_le_mul hcard_d
            (mul_le_mul hcard_p hJr (Finset.sum_nonneg fun _ _ => hnn_W _) (by positivity))
            (mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun _ _ => hnn_W _)) (by positivity)
        _ = 2 ^ 100 * M50 * (H : ℝ) ^ 3 / ((p : ℝ) * (r : ℝ) * (d : ℝ)) := by ring
    have hAB : ∑ a ∈ multSet H d, ∑ _c ∈ multSet H r, ∑ b ∈ multSet H p,
        (if a ≠ b then W50 (if a < b then b - a else a - b) else 0) ≤
        2 * 2 ^ 100 * M50 * (H : ℝ) ^ 3 / ((p : ℝ) * (r : ℝ) * (d : ℝ)) := by
      calc
        ∑ a ∈ multSet H d, ∑ _c ∈ multSet H r, ∑ b ∈ multSet H p,
            (if a ≠ b then W50 (if a < b then b - a else a - b) else 0)
            ≤ ∑ _a ∈ multSet H d, ∑ _c ∈ multSet H r,
                (2 * (2 ^ 100 : ℝ) * M50 * ((H : ℝ) / p)) := by
          refine Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun _ _ => ?_
          have hpa : p ∣ a := (Nat.dvd_lcm_left p r).trans (mem_filter.mp ha).2
          have haH : a ≤ H := (mem_Ioc.mp (mem_filter.mp ha).1).2
          calc
            ∑ b ∈ multSet H p, (if a ≠ b then W50 (if a < b then b - a else a - b) else 0)
                ≤ 2 * (V p) ^ 50 * ((H : ℝ) / p * M50) := sum_W50_diff_multSet H p a hp.pos hpa haH
            _ ≤ 2 * (2 ^ 100 : ℝ) * ((H : ℝ) / p * M50) := by
              have := M50_pos
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (V50_prime_le hp) (by norm_num)) (by positivity)
            _ = 2 * (2 ^ 100 : ℝ) * M50 * ((H : ℝ) / p) := by ring
        _ = ((multSet H d).card : ℝ) * (((multSet H r).card : ℝ) *
              (2 * (2 ^ 100 : ℝ) * M50 * ((H : ℝ) / p))) := by
          simp_rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((H : ℝ) / d) * (((H : ℝ) / r) * (2 * (2 ^ 100 : ℝ) * M50 * ((H : ℝ) / p))) := by
          have := M50_pos
          exact mul_le_mul hcard_d
            (mul_le_mul_of_nonneg_right hcard_r (by positivity)) (by positivity) (by positivity)
        _ = 2 * 2 ^ 100 * M50 * (H : ℝ) ^ 3 / ((p : ℝ) * (r : ℝ) * (d : ℝ)) := by ring
    have hAC : ∑ a ∈ multSet H d, ∑ _b ∈ multSet H p, ∑ c ∈ multSet H r,
        (if a ≠ c then W50 (if a < c then c - a else a - c) else 0) ≤
        2 * 2 ^ 100 * M50 * (H : ℝ) ^ 3 / ((p : ℝ) * (r : ℝ) * (d : ℝ)) := by
      calc
        ∑ a ∈ multSet H d, ∑ _b ∈ multSet H p, ∑ c ∈ multSet H r,
            (if a ≠ c then W50 (if a < c then c - a else a - c) else 0)
            ≤ ∑ _a ∈ multSet H d, ∑ _b ∈ multSet H p,
                (2 * (2 ^ 100 : ℝ) * M50 * ((H : ℝ) / r)) := by
          refine Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun _ _ => ?_
          have hra : r ∣ a := (Nat.dvd_lcm_right p r).trans (mem_filter.mp ha).2
          have haH : a ≤ H := (mem_Ioc.mp (mem_filter.mp ha).1).2
          calc
            ∑ c ∈ multSet H r, (if a ≠ c then W50 (if a < c then c - a else a - c) else 0)
                ≤ 2 * (V r) ^ 50 * ((H : ℝ) / r * M50) := sum_W50_diff_multSet H r a hr.pos hra haH
            _ ≤ 2 * (2 ^ 100 : ℝ) * ((H : ℝ) / r * M50) := by
              have := M50_pos
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (V50_prime_le hr) (by norm_num)) (by positivity)
            _ = 2 * (2 ^ 100 : ℝ) * M50 * ((H : ℝ) / r) := by ring
        _ = ((multSet H d).card : ℝ) * (((multSet H p).card : ℝ) *
              (2 * (2 ^ 100 : ℝ) * M50 * ((H : ℝ) / r))) := by
          simp_rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((H : ℝ) / d) * (((H : ℝ) / p) * (2 * (2 ^ 100 : ℝ) * M50 * ((H : ℝ) / r))) := by
          have := M50_pos
          exact mul_le_mul hcard_d
            (mul_le_mul_of_nonneg_right hcard_p (by positivity)) (by positivity) (by positivity)
        _ = 2 * 2 ^ 100 * M50 * (H : ℝ) ^ 3 / ((p : ℝ) * (r : ℝ) * (d : ℝ)) := by ring
    have hBC : ∑ _a ∈ multSet H d, ∑ b ∈ multSet H p, ∑ c ∈ multSet H r,
        (if b ≠ c then W50 (if b < c then c - b else b - c) else 0) ≤
        4 * 2 ^ 100 * M50 * (H : ℝ) ^ 3 / ((p : ℝ) * (r : ℝ) * (d : ℝ)) := by
      rw [Finset.sum_const, nsmul_eq_mul]
      by_cases hpr : p = r
      · subst hpr
        have hbc_le : ∑ b ∈ multSet H p, ∑ c ∈ multSet H p,
            (if b ≠ c then W50 (if b < c then c - b else b - c) else 0) ≤
            2 * (2 ^ 100 : ℝ) * M50 * (H : ℝ) ^ 2 / (p : ℝ) ^ 2 := by
          calc
            ∑ b ∈ multSet H p, ∑ c ∈ multSet H p,
                (if b ≠ c then W50 (if b < c then c - b else b - c) else 0)
                ≤ ∑ _b ∈ multSet H p, (2 * (2 ^ 100 : ℝ) * M50 * ((H : ℝ) / p)) := by
              refine Finset.sum_le_sum fun b hb => ?_
              have hpb : p ∣ b := (mem_filter.mp hb).2
              have hbH : b ≤ H := (mem_Ioc.mp (mem_filter.mp hb).1).2
              calc
                ∑ c ∈ multSet H p, (if b ≠ c then W50 (if b < c then c - b else b - c) else 0)
                    ≤ 2 * (V p) ^ 50 * ((H : ℝ) / p * M50) := sum_W50_diff_multSet H p b hp.pos hpb hbH
                _ ≤ 2 * (2 ^ 100 : ℝ) * ((H : ℝ) / p * M50) := by
                  have := M50_pos
                  exact mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_left (V50_prime_le hp) (by norm_num)) (by positivity)
                _ = 2 * (2 ^ 100 : ℝ) * M50 * ((H : ℝ) / p) := by ring
            _ = ((multSet H p).card : ℝ) * (2 * (2 ^ 100 : ℝ) * M50 * ((H : ℝ) / p)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ ((H : ℝ) / p) * (2 * (2 ^ 100 : ℝ) * M50 * ((H : ℝ) / p)) := by
              have := M50_pos
              exact mul_le_mul_of_nonneg_right hcard_p (by positivity)
            _ = 2 * (2 ^ 100 : ℝ) * M50 * (H : ℝ) ^ 2 / (p : ℝ) ^ 2 := by ring
        calc
          ((multSet H d).card : ℝ) * ∑ b ∈ multSet H p, ∑ c ∈ multSet H p,
              (if b ≠ c then W50 (if b < c then c - b else b - c) else 0)
              ≤ ((H : ℝ) / d) * (2 * (2 ^ 100 : ℝ) * M50 * (H : ℝ) ^ 2 / (p : ℝ) ^ 2) :=
            mul_le_mul hcard_d hbc_le
              (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ite_nonneg (hnn_W _))
              (by positivity)
          _ = 2 * (2 ^ 100 : ℝ) * M50 * (H : ℝ) ^ 3 / ((p : ℝ) * (p : ℝ) * (d : ℝ)) := by ring
          _ ≤ 4 * 2 ^ 100 * M50 * (H : ℝ) ^ 3 / ((p : ℝ) * (p : ℝ) * (d : ℝ)) := by
            have hnn : 0 ≤ 2 ^ 100 * M50 * (H : ℝ) ^ 3 / ((p : ℝ) * (p : ℝ) * (d : ℝ)) := by
              have := M50_pos; positivity
            linarith [show 2 * (2 ^ 100 : ℝ) * M50 * (H : ℝ) ^ 3 / ((p : ℝ) * (p : ℝ) * (d : ℝ)) =
                2 * (2 ^ 100 * M50 * (H : ℝ) ^ 3 / ((p : ℝ) * (p : ℝ) * (d : ℝ))) by ring,
              show 4 * (2 ^ 100 : ℝ) * M50 * (H : ℝ) ^ 3 / ((p : ℝ) * (p : ℝ) * (d : ℝ)) =
                4 * (2 ^ 100 * M50 * (H : ℝ) ^ 3 / ((p : ℝ) * (p : ℝ) * (d : ℝ))) by ring]
      · have hcop : Nat.Coprime p r := (Nat.coprime_primes hp hr).mpr hpr
        have hd_mul : d = p * r := hcop.lcm_eq_mul
        have hpr_le_H : (p : ℝ) * (r : ℝ) ≤ H := by
          have : p * r ≤ H := hd_mul ▸ hd_le_H
          exact_mod_cast this
        have h1_le : (1 : ℝ) ≤ (H : ℝ) / ((p : ℝ) * (r : ℝ)) :=
          (one_le_div (by have := hp.pos; have := hr.pos; positivity)).mpr hpr_le_H
        have hcr := sum_cross_W50_ne_le hp hr hpr H
        have hbc_le : ∑ b ∈ multSet H p, ∑ c ∈ multSet H r,
            (if b ≠ c then W50 (if b < c then c - b else b - c) else 0) ≤
            4 * (2 ^ 100 : ℝ) * M50 * (H : ℝ) ^ 2 / ((p : ℝ) * (r : ℝ)) := by
          have h2 : 2 * ((H : ℝ) / ((p : ℝ) * (r : ℝ)) + 1) * ((H : ℝ) * M50) ≤
              4 * ((H : ℝ) / ((p : ℝ) * (r : ℝ))) * ((H : ℝ) * M50) := by
            have := M50_pos
            exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
          have h3 : 4 * ((H : ℝ) / ((p : ℝ) * (r : ℝ))) * ((H : ℝ) * M50) =
              4 * M50 * (H : ℝ) ^ 2 / ((p : ℝ) * (r : ℝ)) := by ring
          have h4 : 4 * M50 * (H : ℝ) ^ 2 / ((p : ℝ) * (r : ℝ)) ≤
              4 * (2 ^ 100 : ℝ) * M50 * (H : ℝ) ^ 2 / ((p : ℝ) * (r : ℝ)) := by
            have hnn : 0 ≤ 4 * M50 * (H : ℝ) ^ 2 / ((p : ℝ) * (r : ℝ)) := by
              have := M50_pos; positivity
            calc
              4 * M50 * (H : ℝ) ^ 2 / ((p : ℝ) * (r : ℝ))
                  = 1 * (4 * M50 * (H : ℝ) ^ 2 / ((p : ℝ) * (r : ℝ))) := (one_mul _).symm
              _ ≤ (2 ^ 100 : ℝ) * (4 * M50 * (H : ℝ) ^ 2 / ((p : ℝ) * (r : ℝ))) :=
                mul_le_mul_of_nonneg_right one_le_pow100 hnn
              _ = 4 * (2 ^ 100 : ℝ) * M50 * (H : ℝ) ^ 2 / ((p : ℝ) * (r : ℝ)) := by ring
          exact (hcr.trans h2).trans (h3.le.trans h4)
        calc
          ((multSet H d).card : ℝ) * ∑ b ∈ multSet H p, ∑ c ∈ multSet H r,
              (if b ≠ c then W50 (if b < c then c - b else b - c) else 0)
              ≤ ((H : ℝ) / d) * (4 * (2 ^ 100 : ℝ) * M50 * (H : ℝ) ^ 2 / ((p : ℝ) * (r : ℝ))) :=
            mul_le_mul hcard_d hbc_le
              (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ite_nonneg (hnn_W _))
              (by positivity)
          _ = 4 * 2 ^ 100 * M50 * (H : ℝ) ^ 3 / ((p : ℝ) * (r : ℝ) * (d : ℝ)) := by ring
    have hsum11 :
        2 ^ 100 * M50 * (H : ℝ) ^ 3 / ((p : ℝ) * (r : ℝ) * (d : ℝ)) +
        2 ^ 100 * M50 * (H : ℝ) ^ 3 / ((p : ℝ) * (r : ℝ) * (d : ℝ)) +
        2 ^ 100 * M50 * (H : ℝ) ^ 3 / ((p : ℝ) * (r : ℝ) * (d : ℝ)) +
        2 * 2 ^ 100 * M50 * (H : ℝ) ^ 3 / ((p : ℝ) * (r : ℝ) * (d : ℝ)) +
        2 * 2 ^ 100 * M50 * (H : ℝ) ^ 3 / ((p : ℝ) * (r : ℝ) * (d : ℝ)) +
        4 * 2 ^ 100 * M50 * (H : ℝ) ^ 3 / ((p : ℝ) * (r : ℝ) * (d : ℝ)) =
        11 * 2 ^ 100 * M50 * (H : ℝ) ^ 3 / ((p : ℝ) * (r : ℝ) * (d : ℝ)) := by ring
    exact hstep1.trans ((add_le_add (add_le_add (add_le_add (add_le_add (add_le_add hA hB) hC) hAB) hAC) hBC).trans_eq hsum11)

lemma case4_bound {X H : ℕ} {t : ℝ} (hg : Good5 X H t) :
    ∑ p ∈ Iset H, ∑ r ∈ Iset H,
      ∑ h1 ∈ multSet H p, ∑ k1 ∈ (multSet H p).filter (fun k => h1 < k),
        ∑ h2 ∈ multSet H r, ∑ k2 ∈ (multSet H r).filter (fun k => h2 < k),
          (if ({0, h1, k1, h2, k2} : Finset ℕ).card = 4 then
            ((cluster X {0, h1, k1, h2, k2}).card : ℝ) else 0) ≤
      88 * 2 ^ 100 * K5 * M50 * (Z2 + Z2 ^ 2) * t ^ 3 * nP X := by
  have hcl4 : ∀ a b c : ℕ, 0 < a → 0 < b → 0 < c → a ≠ b → a ≠ c → b ≠ c →
      ((cluster X {0, a, b, c}).card : ℝ) ≤ (2 * K5 * nP X / (Real.log X) ^ 3) * W4 a b c := by
    intro a b c ha hb hc hab hac hbc
    have hcard : ({0, a, b, c} : Finset ℕ).card = 4 := by
      rw [card_insert_of_notMem (by simp; omega), card_insert_of_notMem (by simp; omega),
        card_pair hbc]
    have hcb := cluster5_bound hg (A := {0, a, b, c}) (by omega) (by omega)
    rw [hcard] at hcb
    have hsum_le : ∑ ab ∈ (({0, a, b, c} : Finset ℕ) ×ˢ {0, a, b, c}).filter (fun ab => ab.1 < ab.2),
        W50 (ab.2 - ab.1) ≤ W4 a b c := by
      let L6 : List (ℕ × ℕ) :=
        [(0, a), (0, b), (0, c), (min a b, max a b), (min a c, max a c), (min b c, max b c)]
      have hsub : (({0, a, b, c} : Finset ℕ) ×ˢ {0, a, b, c}).filter (fun ab => ab.1 < ab.2) ⊆
          L6.toFinset := by
        intro ⟨x, y⟩ hxy
        obtain ⟨hpr, hlt⟩ := mem_filter.mp hxy
        obtain ⟨hx, hy⟩ := mem_product.mp hpr
        simp only [mem_insert, mem_singleton] at hx hy
        simp only [L6, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
        rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;>
          first
          | omega
          | (left; exact ⟨rfl, rfl⟩)
          | (right; left; exact ⟨rfl, rfl⟩)
          | (right; right; left; exact ⟨rfl, rfl⟩)
          | (right; right; right; left; exact ⟨by omega, by omega⟩)
          | (right; right; right; right; left; exact ⟨by omega, by omega⟩)
          | (right; right; right; right; right; exact ⟨by omega, by omega⟩)
      have hle_S6 : ∑ ab ∈ (({0, a, b, c} : Finset ℕ) ×ˢ {0, a, b, c}).filter (fun ab => ab.1 < ab.2),
          W50 (ab.2 - ab.1) ≤ ∑ ab ∈ L6.toFinset, W50 (ab.2 - ab.1) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => (W50_pos _).le)
      have hdiff_mm : ∀ u v : ℕ, max u v - min u v = if u < v then v - u else u - v := by
        intro u v; split_ifs <;> omega
      have hS6_le : ∑ ab ∈ L6.toFinset, W50 (ab.2 - ab.1) ≤ W4 a b c := by
        refine (sum_toFinset_le L6 (fun ab => W50 (ab.2 - ab.1)) (fun _ => (W50_pos _).le)).trans ?_
        dsimp only [L6]; unfold W4
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.sub_zero, hdiff_mm, add_zero]
        linarith
      exact hle_S6.trans hS6_le
    exact hcb.trans (mul_le_mul_of_nonneg_left hsum_le
      (by have := K5pos; have := hg.npos; have := hg.lp; positivity))
  have hpr_bd : ∀ p ∈ Iset H, ∀ r ∈ Iset H,
      ∑ h1 ∈ multSet H p, ∑ k1 ∈ (multSet H p).filter (fun k => h1 < k),
        ∑ h2 ∈ multSet H r, ∑ k2 ∈ (multSet H r).filter (fun k => h2 < k),
          (if ({0, h1, k1, h2, k2} : Finset ℕ).card = 4 then
            ((cluster X {0, h1, k1, h2, k2}).card : ℝ) else 0) ≤
        (2 * K5 * nP X / (Real.log X) ^ 3) *
          (4 * (11 * 2 ^ 100 * M50 * (H : ℝ) ^ 3 / ((p : ℝ) * (r : ℝ) * (Nat.lcm p r : ℝ)))) := by
    intro p hp r hr
    have hp' := (mem_Iset.mp hp).2.2
    have hr' := (mem_Iset.mp hr).2.2
    set d := Nat.lcm p r
    set T := ∑ a ∈ multSet H d, ∑ b ∈ multSet H p, ∑ c ∈ multSet H r,
      if a ≠ b ∧ a ≠ c ∧ b ≠ c then W4 a b c else 0
    have hT_le : T ≤ 11 * 2 ^ 100 * M50 * (H : ℝ) ^ 3 / ((p : ℝ) * (r : ℝ) * (d : ℝ)) :=
      case4_triple_sum_le hp' hr'
    have hfac_nn : 0 ≤ 2 * K5 * nP X / (Real.log X) ^ 3 := by
      have := K5pos; have := hg.npos; have := hg.lp; positivity
    have hsplit4 : ∀ h1 ∈ multSet H p, ∀ k1 ∈ (multSet H p).filter (fun k => h1 < k),
        ∀ h2 ∈ multSet H r, ∀ k2 ∈ (multSet H r).filter (fun k => h2 < k),
        (if ({0, h1, k1, h2, k2} : Finset ℕ).card = 4 then
          ((cluster X {0, h1, k1, h2, k2}).card : ℝ) else 0) ≤
        (2 * K5 * nP X / (Real.log X) ^ 3) *
          ((if h1 = h2 ∧ k1 ≠ k2 then W4 h1 k1 k2 else 0) +
           (if h1 = k2 then W4 h1 k1 h2 else 0) +
           (if k1 = h2 then W4 k1 h1 k2 else 0) +
           (if k1 = k2 ∧ h1 ≠ h2 then W4 k1 h1 h2 else 0)) := by
      intro h1 hh1 k1 hk1 h2 hh2 k2 hk2
      have h10 : 0 < h1 := (mem_Ioc.mp (mem_filter.mp hh1).1).1
      have h1k1 : h1 < k1 := (mem_filter.mp hk1).2
      have h20 : 0 < h2 := (mem_Ioc.mp (mem_filter.mp hh2).1).1
      have h2k2 : h2 < k2 := (mem_filter.mp hk2).2
      have h1nn := ite_nonneg (P := h1 = h2 ∧ k1 ≠ k2) (W4_nonneg h1 k1 k2)
      have h2nn := ite_nonneg (P := h1 = k2) (W4_nonneg h1 k1 h2)
      have h3nn := ite_nonneg (P := k1 = h2) (W4_nonneg k1 h1 k2)
      have h4nn := ite_nonneg (P := k1 = k2 ∧ h1 ≠ h2) (W4_nonneg k1 h1 h2)
      by_cases hc4 : ({0, h1, k1, h2, k2} : Finset ℕ).card = 4
      · rw [ite_eq_left hc4]
        by_cases e1 : h1 = h2 ∧ k1 ≠ k2
        · have heq : ({0, h1, k1, h2, k2} : Finset ℕ) = {0, h1, k1, k2} := by
            ext x; simp only [mem_insert, mem_singleton]; omega
          rw [heq]
          have hb := hcl4 h1 k1 k2 h10 (by omega) (by omega) (by omega) (by omega) e1.2
          have hle : W4 h1 k1 k2 ≤
              (if h1 = h2 ∧ k1 ≠ k2 then W4 h1 k1 k2 else 0) +
              (if h1 = k2 then W4 h1 k1 h2 else 0) +
              (if k1 = h2 then W4 k1 h1 k2 else 0) +
              (if k1 = k2 ∧ h1 ≠ h2 then W4 k1 h1 h2 else 0) := by
            rw [ite_eq_left e1]; linarith
          exact hb.trans (mul_le_mul_of_nonneg_left hle hfac_nn)
        · by_cases e2 : h1 = k2
          · have heq : ({0, h1, k1, h2, k2} : Finset ℕ) = {0, h1, k1, h2} := by
              ext x; simp only [mem_insert, mem_singleton]; omega
            rw [heq]
            have hb := hcl4 h1 k1 h2 h10 (by omega) h20 (by omega) (by omega) (by omega)
            have hle : W4 h1 k1 h2 ≤
                (if h1 = h2 ∧ k1 ≠ k2 then W4 h1 k1 k2 else 0) +
                (if h1 = k2 then W4 h1 k1 h2 else 0) +
                (if k1 = h2 then W4 k1 h1 k2 else 0) +
                (if k1 = k2 ∧ h1 ≠ h2 then W4 k1 h1 h2 else 0) := by
              rw [ite_eq_left e2]; linarith
            exact hb.trans (mul_le_mul_of_nonneg_left hle hfac_nn)
          · by_cases e3 : k1 = h2
            · have heq : ({0, h1, k1, h2, k2} : Finset ℕ) = {0, k1, h1, k2} := by
                ext x; simp only [mem_insert, mem_singleton]; omega
              rw [heq]
              have hb := hcl4 k1 h1 k2 (by omega) h10 (by omega) (by omega) (by omega) (by omega)
              have hle : W4 k1 h1 k2 ≤
                  (if h1 = h2 ∧ k1 ≠ k2 then W4 h1 k1 k2 else 0) +
                  (if h1 = k2 then W4 h1 k1 h2 else 0) +
                  (if k1 = h2 then W4 k1 h1 k2 else 0) +
                  (if k1 = k2 ∧ h1 ≠ h2 then W4 k1 h1 h2 else 0) := by
                rw [ite_eq_left e3]; linarith
              exact hb.trans (mul_le_mul_of_nonneg_left hle hfac_nn)
            · by_cases e4 : k1 = k2 ∧ h1 ≠ h2
              · have heq : ({0, h1, k1, h2, k2} : Finset ℕ) = {0, k1, h1, h2} := by
                  ext x; simp only [mem_insert, mem_singleton]; omega
                rw [heq]
                have hb := hcl4 k1 h1 h2 (by omega) h10 h20 (by omega) (by omega) e4.2
                have hle : W4 k1 h1 h2 ≤
                    (if h1 = h2 ∧ k1 ≠ k2 then W4 h1 k1 k2 else 0) +
                    (if h1 = k2 then W4 h1 k1 h2 else 0) +
                    (if k1 = h2 then W4 k1 h1 k2 else 0) +
                    (if k1 = k2 ∧ h1 ≠ h2 then W4 k1 h1 h2 else 0) := by
                  rw [ite_eq_left e4]; linarith
                exact hb.trans (mul_le_mul_of_nonneg_left hle hfac_nn)
              · exfalso
                by_cases h12 : h1 = h2
                · have hk12 : k1 = k2 := by tauto
                  have h3 : ({0, h1, k1, h2, k2} : Finset ℕ) = {0, h1, k1} := by
                    ext x; simp only [mem_insert, mem_singleton]; omega
                  rw [h3, card_insert_of_notMem (by simp; omega), card_pair (by omega)] at hc4
                  omega
                · have hk12 : k1 ≠ k2 := by tauto
                  have h5 : ({0, h1, k1, h2, k2} : Finset ℕ).card = 5 := by
                    rw [card_insert_of_notMem (by simp; omega),
                      card_insert_of_notMem (by simp; omega),
                      card_insert_of_notMem (by simp; omega), card_pair (by omega)]
                  omega
      · rw [ite_eq_right hc4]
        exact mul_nonneg hfac_nn (by linarith)
    have hmem_d : ∀ x, x ∈ multSet H p → x ∈ multSet H r → x ∈ multSet H d := fun x hxp hxr =>
      mem_filter.mpr ⟨(mem_filter.mp hxp).1, Nat.lcm_dvd (mem_filter.mp hxp).2 (mem_filter.mp hxr).2⟩
    have hsub_dp : multSet H d ⊆ multSet H p := fun x hx =>
      mem_filter.mpr ⟨(mem_filter.mp hx).1, (Nat.dvd_lcm_left p r).trans (mem_filter.mp hx).2⟩
    have hsub_dr : multSet H d ⊆ multSet H r := fun x hx =>
      mem_filter.mpr ⟨(mem_filter.mp hx).1, (Nat.dvd_lcm_right p r).trans (mem_filter.mp hx).2⟩
    have hT_eq : T = ∑ a ∈ multSet H p, if a ∈ multSet H d then
        ∑ b ∈ multSet H p, ∑ c ∈ multSet H r, if a ≠ b ∧ a ≠ c ∧ b ≠ c then W4 a b c else 0
        else 0 := by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext a; simp only [mem_filter]; exact ⟨fun h => ⟨hsub_dp h, h⟩, fun h => h.2⟩
    have hS1 : ∑ h1 ∈ multSet H p, ∑ k1 ∈ (multSet H p).filter (fun k => h1 < k),
        ∑ h2 ∈ multSet H r, ∑ k2 ∈ (multSet H r).filter (fun k => h2 < k),
          (if h1 = h2 ∧ k1 ≠ k2 then W4 h1 k1 k2 else 0) ≤ T := by
      rw [hT_eq]
      refine Finset.sum_le_sum fun h1 hh1 => ?_
      by_cases h1r : h1 ∈ multSet H r
      · rw [ite_eq_left (hmem_d h1 hh1 h1r)]
        refine (Finset.sum_le_sum fun k1 hk1 => ?_).trans
          (Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
            (fun _ _ _ => Finset.sum_nonneg fun _ _ => ite_nonneg (W4_nonneg _ _ _)))
        have hlt1 := (mem_filter.mp hk1).2
        rw [Finset.sum_eq_single h1]
        · refine (Finset.sum_le_sum fun k2 hk2 => ?_).trans
            (Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
              (fun _ _ _ => ite_nonneg (W4_nonneg _ _ _)))
          have hlt2 := (mem_filter.mp hk2).2
          split_ifs with ha hb
          · exact le_rfl
          · exfalso; exact hb ⟨by omega, by omega, ha.2⟩
          · exact W4_nonneg _ _ _
          · exact le_rfl
        · intro h2 _ hne
          exact Finset.sum_eq_zero fun k2 _ => by rw [ite_eq_right]; exact fun h => hne h.1.symm
        · intro h; exact absurd h1r h
      · rw [ite_eq_right (fun hd' => h1r (hsub_dr hd'))]
        exact le_of_eq (Finset.sum_eq_zero fun k1 _ => Finset.sum_eq_zero fun h2 hh2 =>
          Finset.sum_eq_zero fun k2 _ => by rw [ite_eq_right]; rintro ⟨rfl, _⟩; exact h1r hh2)
    have hS2 : ∑ h1 ∈ multSet H p, ∑ k1 ∈ (multSet H p).filter (fun k => h1 < k),
        ∑ h2 ∈ multSet H r, ∑ k2 ∈ (multSet H r).filter (fun k => h2 < k),
          (if h1 = k2 then W4 h1 k1 h2 else 0) ≤ T := by
      rw [hT_eq]
      refine Finset.sum_le_sum fun h1 hh1 => ?_
      by_cases h1r : h1 ∈ multSet H r
      · rw [ite_eq_left (hmem_d h1 hh1 h1r)]
        refine (Finset.sum_le_sum fun k1 hk1 => ?_).trans
          (Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
            (fun _ _ _ => Finset.sum_nonneg fun _ _ => ite_nonneg (W4_nonneg _ _ _)))
        have hlt1 := (mem_filter.mp hk1).2
        refine Finset.sum_le_sum fun h2 _ => ?_
        by_cases h2lt : h2 < h1
        · rw [Finset.sum_eq_single h1]
          · rw [ite_eq_left rfl, ite_eq_left ⟨by omega, by omega, by omega⟩]
          · intro k2 _ hne; rw [ite_eq_right hne.symm]
          · intro h; exact absurd (mem_filter.mpr ⟨h1r, h2lt⟩) h
        · have hz : ∑ k2 ∈ (multSet H r).filter (fun k => h2 < k),
              (if h1 = k2 then W4 h1 k1 h2 else 0) = 0 := by
            refine Finset.sum_eq_zero fun k2 hk2 => by
              rw [ite_eq_right]; have := (mem_filter.mp hk2).2; omega
          rw [hz]; exact ite_nonneg (W4_nonneg _ _ _)
      · rw [ite_eq_right (fun hd' => h1r (hsub_dr hd'))]
        exact le_of_eq (Finset.sum_eq_zero fun k1 _ => Finset.sum_eq_zero fun h2 _ =>
          Finset.sum_eq_zero fun k2 hk2 => by
            rw [ite_eq_right]; rintro rfl; exact h1r (mem_filter.mp hk2).1)
    have hS3 : ∑ h1 ∈ multSet H p, ∑ k1 ∈ (multSet H p).filter (fun k => h1 < k),
        ∑ h2 ∈ multSet H r, ∑ k2 ∈ (multSet H r).filter (fun k => h2 < k),
          (if k1 = h2 then W4 k1 h1 k2 else 0) ≤ T := by
      have hrew : ∑ h1 ∈ multSet H p, ∑ k1 ∈ (multSet H p).filter (fun k => h1 < k),
          ∑ h2 ∈ multSet H r, ∑ k2 ∈ (multSet H r).filter (fun k => h2 < k),
            (if k1 = h2 then W4 k1 h1 k2 else 0) =
          ∑ k1 ∈ multSet H p, ∑ h1 ∈ multSet H p,
            if h1 < k1 then ∑ h2 ∈ multSet H r, ∑ k2 ∈ (multSet H r).filter (fun k => h2 < k),
              (if k1 = h2 then W4 k1 h1 k2 else 0) else 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun h1 _ => ?_
        rw [Finset.sum_filter]
      rw [hrew, hT_eq]
      refine Finset.sum_le_sum fun k1 hk1 => ?_
      by_cases k1r : k1 ∈ multSet H r
      · rw [ite_eq_left (hmem_d k1 hk1 k1r)]
        refine Finset.sum_le_sum fun h1 _ => ?_
        by_cases h1lt : h1 < k1
        · rw [ite_eq_left h1lt, Finset.sum_eq_single k1]
          · refine (Finset.sum_le_sum fun k2 hk2 => ?_).trans
              (Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
                (fun _ _ _ => ite_nonneg (W4_nonneg _ _ _)))
            have hlt2 := (mem_filter.mp hk2).2
            rw [ite_eq_left rfl, ite_eq_left ⟨by omega, by omega, by omega⟩]
          · intro h2 _ hne
            exact Finset.sum_eq_zero fun k2 _ => by rw [ite_eq_right]; exact hne.symm
          · intro h; exact absurd k1r h
        · rw [ite_eq_right h1lt]
          exact Finset.sum_nonneg fun _ _ => ite_nonneg (W4_nonneg _ _ _)
      · rw [ite_eq_right (fun hd' => k1r (hsub_dr hd'))]
        exact le_of_eq (Finset.sum_eq_zero fun h1 _ => by
          split_ifs
          · exact Finset.sum_eq_zero fun h2 hh2 => Finset.sum_eq_zero fun k2 _ => by
              rw [ite_eq_right]; rintro rfl; exact k1r hh2
          · rfl)
    have hS4 : ∑ h1 ∈ multSet H p, ∑ k1 ∈ (multSet H p).filter (fun k => h1 < k),
        ∑ h2 ∈ multSet H r, ∑ k2 ∈ (multSet H r).filter (fun k => h2 < k),
          (if k1 = k2 ∧ h1 ≠ h2 then W4 k1 h1 h2 else 0) ≤ T := by
      have hrew : ∑ h1 ∈ multSet H p, ∑ k1 ∈ (multSet H p).filter (fun k => h1 < k),
          ∑ h2 ∈ multSet H r, ∑ k2 ∈ (multSet H r).filter (fun k => h2 < k),
            (if k1 = k2 ∧ h1 ≠ h2 then W4 k1 h1 h2 else 0) =
          ∑ k1 ∈ multSet H p, ∑ h1 ∈ multSet H p,
            if h1 < k1 then ∑ h2 ∈ multSet H r, ∑ k2 ∈ (multSet H r).filter (fun k => h2 < k),
              (if k1 = k2 ∧ h1 ≠ h2 then W4 k1 h1 h2 else 0) else 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun h1 _ => ?_
        rw [Finset.sum_filter]
      rw [hrew, hT_eq]
      refine Finset.sum_le_sum fun k1 hk1 => ?_
      by_cases k1r : k1 ∈ multSet H r
      · rw [ite_eq_left (hmem_d k1 hk1 k1r)]
        refine Finset.sum_le_sum fun h1 _ => ?_
        by_cases h1lt : h1 < k1
        · rw [ite_eq_left h1lt]
          refine Finset.sum_le_sum fun h2 _ => ?_
          by_cases h2lt : h2 < k1
          · rw [Finset.sum_eq_single k1]
            · split_ifs with ha hb
              · exact le_rfl
              · exfalso; exact hb ⟨by omega, by omega, ha.2⟩
              · exact W4_nonneg _ _ _
              · exact le_rfl
            · intro k2 _ hne; rw [ite_eq_right (fun h => hne h.1.symm)]
            · intro h; exact absurd (mem_filter.mpr ⟨k1r, h2lt⟩) h
          · have hz : ∑ k2 ∈ (multSet H r).filter (fun k => h2 < k),
                (if k1 = k2 ∧ h1 ≠ h2 then W4 k1 h1 h2 else 0) = 0 := by
              refine Finset.sum_eq_zero fun k2 hk2 => by
                rw [ite_eq_right]; have := (mem_filter.mp hk2).2; rintro ⟨rfl, _⟩; omega
            rw [hz]; exact ite_nonneg (W4_nonneg _ _ _)
        · rw [ite_eq_right h1lt]
          exact Finset.sum_nonneg fun _ _ => ite_nonneg (W4_nonneg _ _ _)
      · rw [ite_eq_right (fun hd' => k1r (hsub_dr hd'))]
        exact le_of_eq (Finset.sum_eq_zero fun h1 _ => by
          split_ifs
          · exact Finset.sum_eq_zero fun h2 _ => Finset.sum_eq_zero fun k2 hk2 => by
              rw [ite_eq_right]; rintro ⟨rfl, _⟩; exact k1r (mem_filter.mp hk2).1
          · rfl)
    calc
      ∑ h1 ∈ multSet H p, ∑ k1 ∈ (multSet H p).filter (fun k => h1 < k),
          ∑ h2 ∈ multSet H r, ∑ k2 ∈ (multSet H r).filter (fun k => h2 < k),
            (if ({0, h1, k1, h2, k2} : Finset ℕ).card = 4 then
              ((cluster X {0, h1, k1, h2, k2}).card : ℝ) else 0)
          ≤ (2 * K5 * nP X / (Real.log X) ^ 3) *
              ((∑ h1 ∈ multSet H p, ∑ k1 ∈ (multSet H p).filter (fun k => h1 < k),
                  ∑ h2 ∈ multSet H r, ∑ k2 ∈ (multSet H r).filter (fun k => h2 < k),
                    if h1 = h2 ∧ k1 ≠ k2 then W4 h1 k1 k2 else 0) +
               (∑ h1 ∈ multSet H p, ∑ k1 ∈ (multSet H p).filter (fun k => h1 < k),
                  ∑ h2 ∈ multSet H r, ∑ k2 ∈ (multSet H r).filter (fun k => h2 < k),
                    if h1 = k2 then W4 h1 k1 h2 else 0) +
               (∑ h1 ∈ multSet H p, ∑ k1 ∈ (multSet H p).filter (fun k => h1 < k),
                  ∑ h2 ∈ multSet H r, ∑ k2 ∈ (multSet H r).filter (fun k => h2 < k),
                    if k1 = h2 then W4 k1 h1 k2 else 0) +
               (∑ h1 ∈ multSet H p, ∑ k1 ∈ (multSet H p).filter (fun k => h1 < k),
                  ∑ h2 ∈ multSet H r, ∑ k2 ∈ (multSet H r).filter (fun k => h2 < k),
                    if k1 = k2 ∧ h1 ≠ h2 then W4 k1 h1 h2 else 0)) := by
        have hsum_le := Finset.sum_le_sum fun h1 hh1 => Finset.sum_le_sum fun k1 hk1 =>
          Finset.sum_le_sum fun h2 hh2 => Finset.sum_le_sum fun k2 hk2 =>
            hsplit4 h1 hh1 k1 hk1 h2 hh2 k2 hk2
        refine hsum_le.trans_eq ?_
        simp_rw [← Finset.mul_sum, Finset.sum_add_distrib]
      _ ≤ (2 * K5 * nP X / (Real.log X) ^ 3) * (4 * T) :=
        mul_le_mul_of_nonneg_left (by linarith) hfac_nn
      _ ≤ (2 * K5 * nP X / (Real.log X) ^ 3) *
          (4 * (11 * 2 ^ 100 * M50 * (H : ℝ) ^ 3 / ((p : ℝ) * (r : ℝ) * (d : ℝ)))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hT_le (by norm_num)) hfac_nn
  have hpr_sum : ∑ p ∈ Iset H, ∑ r ∈ Iset H,
      (1 : ℝ) / ((p : ℝ) * (r : ℝ) * (Nat.lcm p r : ℝ)) ≤ Z2 + Z2 ^ 2 := by
    have hpt : ∀ p ∈ Iset H, ∀ r ∈ Iset H,
        (1 : ℝ) / ((p : ℝ) * (r : ℝ) * (Nat.lcm p r : ℝ)) ≤
          (if p = r then 1 / (p : ℝ) ^ 2 else 0) + 1 / ((p : ℝ) ^ 2 * (r : ℝ) ^ 2) := by
      intro p hp r hr
      have hp' := (mem_Iset.mp hp).2.2
      have hr' := (mem_Iset.mp hr).2.2
      by_cases hpr : p = r
      · subst hpr
        rw [Nat.lcm_self, ite_eq_left rfl]
        have hle : (1 : ℝ) / ((p : ℝ) * (p : ℝ) * (p : ℝ)) ≤ 1 / (p : ℝ) ^ 2 := by
          have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp'.one_le
          have hp0 : (0 : ℝ) < p := by exact_mod_cast hp'.pos
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith
        have : 0 ≤ 1 / ((p : ℝ) ^ 2 * (p : ℝ) ^ 2) := by positivity
        linarith
      · rw [ite_eq_right hpr, zero_add]
        have hcop := (Nat.coprime_primes hp' hr').mpr hpr
        rw [hcop.lcm_eq_mul, Nat.cast_mul]
        exact le_of_eq (by ring)
    calc
      ∑ p ∈ Iset H, ∑ r ∈ Iset H, (1 : ℝ) / ((p : ℝ) * (r : ℝ) * (Nat.lcm p r : ℝ))
          ≤ ∑ p ∈ Iset H, ∑ r ∈ Iset H,
              ((if p = r then 1 / (p : ℝ) ^ 2 else 0) + 1 / ((p : ℝ) ^ 2 * (r : ℝ) ^ 2)) :=
        Finset.sum_le_sum fun p hp => Finset.sum_le_sum fun r hr => hpt p hp r hr
      _ = (∑ p ∈ Iset H, 1 / (p : ℝ) ^ 2) + (∑ p ∈ Iset H, 1 / (p : ℝ) ^ 2) ^ 2 := by
        simp_rw [Finset.sum_add_distrib]
        congr 1
        · refine Finset.sum_congr rfl fun p hp => ?_
          rw [Finset.sum_eq_single p]
          · rw [ite_eq_left rfl]
          · intro r _ hne; rw [ite_eq_right hne.symm]
          · intro h; exact absurd hp h
        · rw [sq, Finset.sum_mul_sum]
          refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun r _ => by ring
      _ ≤ Z2 + Z2 ^ 2 := add_le_add
        (sum_inv_sq_Iset H)
          (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity) (sum_inv_sq_Iset H) 2)
  calc
    ∑ p ∈ Iset H, ∑ r ∈ Iset H,
        ∑ h1 ∈ multSet H p, ∑ k1 ∈ (multSet H p).filter (fun k => h1 < k),
          ∑ h2 ∈ multSet H r, ∑ k2 ∈ (multSet H r).filter (fun k => h2 < k),
            (if ({0, h1, k1, h2, k2} : Finset ℕ).card = 4 then
              ((cluster X {0, h1, k1, h2, k2}).card : ℝ) else 0)
        ≤ ∑ p ∈ Iset H, ∑ r ∈ Iset H,
            (2 * K5 * nP X / (Real.log X) ^ 3) *
              (4 * (11 * 2 ^ 100 * M50 * (H : ℝ) ^ 3 / ((p : ℝ) * (r : ℝ) * (Nat.lcm p r : ℝ)))) :=
      Finset.sum_le_sum fun p hp => Finset.sum_le_sum fun r hr => hpr_bd p hp r hr
    _ = (88 * 2 ^ 100 * K5 * M50 * nP X) * ((H : ℝ) / Real.log X) ^ 3 *
        (∑ p ∈ Iset H, ∑ r ∈ Iset H, (1 : ℝ) / ((p : ℝ) * (r : ℝ) * (Nat.lcm p r : ℝ))) := by
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun r _ => by ring
    _ ≤ (88 * 2 ^ 100 * K5 * M50 * nP X) * t ^ 3 * (Z2 + Z2 ^ 2) := by
      have hHt : ((H : ℝ) / Real.log X) ^ 3 ≤ t ^ 3 :=
        pow_le_pow_left₀ (by have := hg.lp; positivity) ((div_le_iff₀ hg.lp).mpr hg.hle) 3
      have hnn : 0 ≤ 88 * 2 ^ 100 * K5 * M50 * nP X := by
        have := K5pos; have := M50_pos; have := hg.npos; positivity
      exact mul_le_mul (mul_le_mul_of_nonneg_left hHt hnn) hpr_sum
        (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity)
        (mul_nonneg hnn (pow_nonneg hg.tp.le 3))
    _ = 88 * 2 ^ 100 * K5 * M50 * (Z2 + Z2 ^ 2) * t ^ 3 * nP X := by ring

lemma sum_pair_W50_le {H p r : ℕ} (hp : p.Prime) (hr : r.Prime) :
    ∑ x ∈ multSet H p, ∑ y ∈ multSet H r,
        (if x ≠ y then W50 (if x < y then y - x else x - y) else 0) ≤
      2 * 2 ^ 100 * M50 * (H : ℝ) ^ 2 / ((p : ℝ) * (r : ℝ)) + 2 * M50 * (H : ℝ) := by
  by_cases hpr : p = r
  · subst hpr
    have h1 : ∑ x ∈ multSet H p, ∑ y ∈ multSet H p,
        (if x ≠ y then W50 (if x < y then y - x else x - y) else 0) ≤
        2 * 2 ^ 100 * M50 * (H : ℝ) ^ 2 / ((p : ℝ) * (p : ℝ)) := by
      calc
        ∑ x ∈ multSet H p, ∑ y ∈ multSet H p,
            (if x ≠ y then W50 (if x < y then y - x else x - y) else 0)
            ≤ ∑ _x ∈ multSet H p, (2 * (2 ^ 100 : ℝ) * M50 * ((H : ℝ) / p)) := by
          refine Finset.sum_le_sum fun x hx => ?_
          have hpx : p ∣ x := (mem_filter.mp hx).2
          have hxH : x ≤ H := (mem_Ioc.mp (mem_filter.mp hx).1).2
          calc
            ∑ y ∈ multSet H p, (if x ≠ y then W50 (if x < y then y - x else x - y) else 0)
                ≤ 2 * (V p) ^ 50 * ((H : ℝ) / p * M50) := sum_W50_diff_multSet H p x hp.pos hpx hxH
            _ ≤ 2 * (2 ^ 100 : ℝ) * ((H : ℝ) / p * M50) := by
              have := M50_pos
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (V50_prime_le hp) (by norm_num)) (by positivity)
            _ = 2 * (2 ^ 100 : ℝ) * M50 * ((H : ℝ) / p) := by ring
        _ = ((multSet H p).card : ℝ) * (2 * (2 ^ 100 : ℝ) * M50 * ((H : ℝ) / p)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((H : ℝ) / p) * (2 * (2 ^ 100 : ℝ) * M50 * ((H : ℝ) / p)) := by
          have := M50_pos
          exact mul_le_mul_of_nonneg_right (multSet_card_le_div H p) (by positivity)
        _ = 2 * 2 ^ 100 * M50 * (H : ℝ) ^ 2 / ((p : ℝ) * (p : ℝ)) := by ring
    have hnn : 0 ≤ 2 * M50 * (H : ℝ) := by have := M50_pos; positivity
    linarith
  · have hcr := sum_cross_W50_ne_le hp hr hpr H
    have hexp : 2 * ((H : ℝ) / ((p : ℝ) * (r : ℝ)) + 1) * ((H : ℝ) * M50) =
        2 * M50 * (H : ℝ) ^ 2 / ((p : ℝ) * (r : ℝ)) + 2 * M50 * (H : ℝ) := by ring
    have hle : 2 * M50 * (H : ℝ) ^ 2 / ((p : ℝ) * (r : ℝ)) ≤
        2 * 2 ^ 100 * M50 * (H : ℝ) ^ 2 / ((p : ℝ) * (r : ℝ)) := by
      have hnn : 0 ≤ 2 * M50 * (H : ℝ) ^ 2 / ((p : ℝ) * (r : ℝ)) := by have := M50_pos; positivity
      calc
        2 * M50 * (H : ℝ) ^ 2 / ((p : ℝ) * (r : ℝ))
            = 1 * (2 * M50 * (H : ℝ) ^ 2 / ((p : ℝ) * (r : ℝ))) := (one_mul _).symm
        _ ≤ (2 ^ 100 : ℝ) * (2 * M50 * (H : ℝ) ^ 2 / ((p : ℝ) * (r : ℝ))) :=
          mul_le_mul_of_nonneg_right one_le_pow100 hnn
        _ = 2 * 2 ^ 100 * M50 * (H : ℝ) ^ 2 / ((p : ℝ) * (r : ℝ)) := by ring
    linarith

private lemma sum4_const_factor (A B : Finset ℕ) (f : ℕ → ℕ → ℝ) :
    (∑ h1 ∈ A, ∑ _k1 ∈ A, ∑ h2 ∈ B, ∑ _k2 ∈ B, f h1 h2) =
      (A.card : ℝ) * ((B.card : ℝ) * ∑ x ∈ A, ∑ y ∈ B, f x y) ∧
    (∑ h1 ∈ A, ∑ _k1 ∈ A, ∑ _h2 ∈ B, ∑ k2 ∈ B, f h1 k2) =
      (A.card : ℝ) * ((B.card : ℝ) * ∑ x ∈ A, ∑ y ∈ B, f x y) ∧
    (∑ _h1 ∈ A, ∑ k1 ∈ A, ∑ h2 ∈ B, ∑ _k2 ∈ B, f k1 h2) =
      (A.card : ℝ) * ((B.card : ℝ) * ∑ x ∈ A, ∑ y ∈ B, f x y) ∧
    (∑ _h1 ∈ A, ∑ k1 ∈ A, ∑ _h2 ∈ B, ∑ k2 ∈ B, f k1 k2) =
      (A.card : ℝ) * ((B.card : ℝ) * ∑ x ∈ A, ∑ y ∈ B, f x y) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp_rw [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
  · simp_rw [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
  · simp_rw [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
  · simp_rw [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]

lemma case5_bound {X H : ℕ} {t : ℝ} (hg : Good5 X H t) :
    ∑ p ∈ Iset H, ∑ r ∈ Iset H,
      ∑ h1 ∈ multSet H p, ∑ k1 ∈ (multSet H p).filter (fun k => h1 < k),
        ∑ h2 ∈ multSet H r, ∑ k2 ∈ (multSet H r).filter (fun k => h2 < k),
          (if ({0, h1, k1, h2, k2} : Finset ℕ).card = 5 then
            ((cluster X {0, h1, k1, h2, k2}).card : ℝ) else 0) ≤
      (28 * 2 ^ 100 * Z2 ^ 2 + 400) * K5 * M50 * t ^ 4 * nP X := by
  have hcl5 : ∀ h1 k1 h2 k2 : ℕ, 0 < h1 → h1 < k1 → 0 < h2 → h2 < k2 →
      ({0, h1, k1, h2, k2} : Finset ℕ).card = 5 →
      ((cluster X {0, h1, k1, h2, k2}).card : ℝ) ≤
        (2 * K5 * nP X / (Real.log X) ^ 4) * W5 h1 k1 h2 k2 := by
    intro h1 k1 h2 k2 hh1 h1k1 hh2 h2k2 hc5
    have hcb := cluster5_bound hg (A := {0, h1, k1, h2, k2}) (by omega) (by omega)
    rw [hc5] at hcb
    have hcard4 : ∀ a b c d : ℕ, ({a, b, c, d} : Finset ℕ).card ≤ 4 := by
      intro a b c d
      have ha := card_insert_le a {b, c, d}
      have hb := card_insert_le b {c, d}
      have hc := card_insert_le c {d}
      have hd : ({d} : Finset ℕ).card = 1 := card_singleton d
      omega
    have hne : h1 ≠ h2 ∧ h1 ≠ k2 ∧ k1 ≠ h2 ∧ k1 ≠ k2 := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro heq
        have h4 : ({0, h1, k1, h2, k2} : Finset ℕ) = {0, h1, k1, k2} := by
          ext x; simp only [mem_insert, mem_singleton]; omega
        have := hcard4 0 h1 k1 k2; rw [← h4] at this; omega
      · intro heq
        have h4 : ({0, h1, k1, h2, k2} : Finset ℕ) = {0, h1, k1, h2} := by
          ext x; simp only [mem_insert, mem_singleton]; omega
        have := hcard4 0 h1 k1 h2; rw [← h4] at this; omega
      · intro heq
        have h4 : ({0, h1, k1, h2, k2} : Finset ℕ) = {0, h1, k1, k2} := by
          ext x; simp only [mem_insert, mem_singleton]; omega
        have := hcard4 0 h1 k1 k2; rw [← h4] at this; omega
      · intro heq
        have h4 : ({0, h1, k1, h2, k2} : Finset ℕ) = {0, h1, k1, h2} := by
          ext x; simp only [mem_insert, mem_singleton]; omega
        have := hcard4 0 h1 k1 h2; rw [← h4] at this; omega
    let L10 : List (ℕ × ℕ) :=
      [(0, h1), (0, k1), (h1, k1), (0, h2), (0, k2), (h2, k2),
       (min h1 h2, max h1 h2), (min h1 k2, max h1 k2),
       (min k1 h2, max k1 h2), (min k1 k2, max k1 k2)]
    have hsub : (({0, h1, k1, h2, k2} : Finset ℕ) ×ˢ {0, h1, k1, h2, k2}).filter
        (fun ab => ab.1 < ab.2) ⊆ L10.toFinset := by
      intro ⟨x, y⟩ hxy
      obtain ⟨hpr, hlt⟩ := mem_filter.mp hxy
      obtain ⟨hx, hy⟩ := mem_product.mp hpr
      simp only [mem_insert, mem_singleton] at hx hy
      simp only [L10, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
      rcases hx with rfl | rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl | rfl <;>
        first
        | omega
        | (left; exact ⟨rfl, rfl⟩)
        | (right; left; exact ⟨rfl, rfl⟩)
        | (right; right; left; exact ⟨rfl, rfl⟩)
        | (right; right; right; left; exact ⟨rfl, rfl⟩)
        | (right; right; right; right; left; exact ⟨rfl, rfl⟩)
        | (right; right; right; right; right; left; exact ⟨rfl, rfl⟩)
        | (right; right; right; right; right; right; left; exact ⟨by omega, by omega⟩)
        | (right; right; right; right; right; right; right; left; exact ⟨by omega, by omega⟩)
        | (right; right; right; right; right; right; right; right; left; exact ⟨by omega, by omega⟩)
        | (right; right; right; right; right; right; right; right; right; exact ⟨by omega, by omega⟩)
    have hdiff_mm : ∀ u v : ℕ, max u v - min u v = if u < v then v - u else u - v := by
      intro u v; split_ifs <;> omega
    have hS10_le : ∑ ab ∈ L10.toFinset, W50 (ab.2 - ab.1) ≤ W5 h1 k1 h2 k2 := by
      refine (sum_toFinset_le L10 (fun ab => W50 (ab.2 - ab.1)) (fun _ => (W50_pos _).le)).trans ?_
      dsimp only [L10]; unfold W5
      rw [ite_eq_left hne.1, ite_eq_left hne.2.1, ite_eq_left hne.2.2.1, ite_eq_left hne.2.2.2]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.sub_zero, hdiff_mm, add_zero]
      linarith
    have hle_S10 : ∑ ab ∈ (({0, h1, k1, h2, k2} : Finset ℕ) ×ˢ {0, h1, k1, h2, k2}).filter
        (fun ab => ab.1 < ab.2), W50 (ab.2 - ab.1) ≤ ∑ ab ∈ L10.toFinset, W50 (ab.2 - ab.1) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => (W50_pos _).le)
    exact hcb.trans (mul_le_mul_of_nonneg_left (hle_S10.trans hS10_le)
      (by have := K5pos; have := hg.npos; have := hg.lp; positivity))
  have hpr_bd : ∀ p ∈ Iset H, ∀ r ∈ Iset H,
      ∑ h1 ∈ multSet H p, ∑ k1 ∈ (multSet H p).filter (fun k => h1 < k),
        ∑ h2 ∈ multSet H r, ∑ k2 ∈ (multSet H r).filter (fun k => h2 < k),
          (if ({0, h1, k1, h2, k2} : Finset ℕ).card = 5 then
            ((cluster X {0, h1, k1, h2, k2}).card : ℝ) else 0) ≤
        (2 * K5 * nP X / (Real.log X) ^ 4) *
          (14 * 2 ^ 100 * M50 * (H : ℝ) ^ 4 / ((p : ℝ) ^ 2 * (r : ℝ) ^ 2) +
           8 * M50 * (H : ℝ) ^ 3 / ((p : ℝ) * (r : ℝ))) := by
    intro p hp r hr
    have hp' := (mem_Iset.mp hp).2.2
    have hr' := (mem_Iset.mp hr).2.2
    have hcp := multSet_card_le_div H p
    have hcr := multSet_card_le_div H r
    have hpair := sum_pair_W50_le (H := H) hp' hr'
    have hcnt : ∀ (q : ℕ), ∑ h ∈ multSet H q, ∑ _k ∈ (multSet H q).filter (fun k => h < k), (1 : ℝ) ≤
        (H : ℝ) ^ 2 / (q : ℝ) ^ 2 := by
      intro q
      calc
        ∑ h ∈ multSet H q, ∑ _k ∈ (multSet H q).filter (fun k => h < k), (1 : ℝ)
            ≤ ∑ _h ∈ multSet H q, ((multSet H q).card : ℝ) := by
          refine Finset.sum_le_sum fun h _ => ?_
          rw [Finset.sum_const, nsmul_eq_mul, mul_one]
          exact_mod_cast card_filter_le _ _
        _ = ((multSet H q).card : ℝ) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul, sq]
        _ ≤ ((H : ℝ) / q) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) (multSet_card_le_div H q) 2
        _ = (H : ℝ) ^ 2 / (q : ℝ) ^ 2 := by ring
    have hW5_sum : ∑ h1 ∈ multSet H p, ∑ k1 ∈ (multSet H p).filter (fun k => h1 < k),
        ∑ h2 ∈ multSet H r, ∑ k2 ∈ (multSet H r).filter (fun k => h2 < k),
          W5 h1 k1 h2 k2 ≤
        14 * 2 ^ 100 * M50 * (H : ℝ) ^ 4 / ((p : ℝ) ^ 2 * (r : ℝ) ^ 2) +
        8 * M50 * (H : ℝ) ^ 3 / ((p : ℝ) * (r : ℝ)) := by
      have h1_side : ∑ h1 ∈ multSet H p, ∑ k1 ∈ (multSet H p).filter (fun k => h1 < k),
          ∑ _h2 ∈ multSet H r, ∑ _k2 ∈ (multSet H r).filter (fun k => _h2 < k),
            (W50 h1 + W50 k1 + W50 (k1 - h1)) ≤
          3 * 2 ^ 100 * M50 * (H : ℝ) ^ 4 / ((p : ℝ) ^ 2 * (r : ℝ) ^ 2) := by
        have hfac : ∑ h1 ∈ multSet H p, ∑ k1 ∈ (multSet H p).filter (fun k => h1 < k),
            ∑ h2 ∈ multSet H r, ∑ _k2 ∈ (multSet H r).filter (fun k => h2 < k),
              (W50 h1 + W50 k1 + W50 (k1 - h1)) =
            (∑ h1 ∈ multSet H p, ∑ k1 ∈ (multSet H p).filter (fun k => h1 < k),
              (W50 h1 + W50 k1 + W50 (k1 - h1))) *
            (∑ h2 ∈ multSet H r, ∑ _k2 ∈ (multSet H r).filter (fun k => h2 < k), (1 : ℝ)) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun h1 _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun k1 _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun h2 _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k2 _ => by ring
        rw [hfac]
        calc
          (∑ h1 ∈ multSet H p, ∑ k1 ∈ (multSet H p).filter (fun k => h1 < k),
              (W50 h1 + W50 k1 + W50 (k1 - h1))) *
            (∑ h2 ∈ multSet H r, ∑ _k2 ∈ (multSet H r).filter (fun k => h2 < k), (1 : ℝ))
              ≤ (3 * 2 ^ 100 * M50 * (H : ℝ) ^ 2 / (p : ℝ) ^ 2) * ((H : ℝ) ^ 2 / (r : ℝ) ^ 2) :=
            mul_le_mul (sum_side_W50_le H p (Jd50_prime_le H hp')) (hcnt r)
              (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by norm_num)
              (by have := M50_pos; positivity)
          _ = 3 * 2 ^ 100 * M50 * (H : ℝ) ^ 4 / ((p : ℝ) ^ 2 * (r : ℝ) ^ 2) := by ring
      have h2_side : ∑ h1 ∈ multSet H p, ∑ _k1 ∈ (multSet H p).filter (fun k => h1 < k),
          ∑ h2 ∈ multSet H r, ∑ k2 ∈ (multSet H r).filter (fun k => h2 < k),
            (W50 h2 + W50 k2 + W50 (k2 - h2)) ≤
          3 * 2 ^ 100 * M50 * (H : ℝ) ^ 4 / ((p : ℝ) ^ 2 * (r : ℝ) ^ 2) := by
        have hfac : ∑ h1 ∈ multSet H p, ∑ _k1 ∈ (multSet H p).filter (fun k => h1 < k),
            ∑ h2 ∈ multSet H r, ∑ k2 ∈ (multSet H r).filter (fun k => h2 < k),
              (W50 h2 + W50 k2 + W50 (k2 - h2)) =
            (∑ h1 ∈ multSet H p, ∑ _k1 ∈ (multSet H p).filter (fun k => h1 < k), (1 : ℝ)) *
            (∑ h2 ∈ multSet H r, ∑ k2 ∈ (multSet H r).filter (fun k => h2 < k),
              (W50 h2 + W50 k2 + W50 (k2 - h2))) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun h1 _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun k1 _ => by ring
        rw [hfac]
        calc
          (∑ h1 ∈ multSet H p, ∑ _k1 ∈ (multSet H p).filter (fun k => h1 < k), (1 : ℝ)) *
            (∑ h2 ∈ multSet H r, ∑ k2 ∈ (multSet H r).filter (fun k => h2 < k),
              (W50 h2 + W50 k2 + W50 (k2 - h2)))
              ≤ ((H : ℝ) ^ 2 / (p : ℝ) ^ 2) * (3 * 2 ^ 100 * M50 * (H : ℝ) ^ 2 / (r : ℝ) ^ 2) :=
            mul_le_mul (hcnt p) (sum_side_W50_le H r (Jd50_prime_le H hr'))
              (Finset.sum_nonneg fun h2 _ => Finset.sum_nonneg fun k2 _ => by
                linarith [W50_pos h2, W50_pos k2, W50_pos (k2 - h2)])
              (by positivity)
          _ = 3 * 2 ^ 100 * M50 * (H : ℝ) ^ 4 / ((p : ℝ) ^ 2 * (r : ℝ) ^ 2) := by ring
      have hcross_gen : ∀ (f : ℕ → ℕ → ℕ → ℕ → ℝ),
          (∀ h1 k1 h2 k2, 0 ≤ f h1 k1 h2 k2) →
          (∑ h1 ∈ multSet H p, ∑ k1 ∈ multSet H p, ∑ h2 ∈ multSet H r, ∑ k2 ∈ multSet H r,
            f h1 k1 h2 k2) ≤
            2 * 2 ^ 100 * M50 * (H : ℝ) ^ 4 / ((p : ℝ) ^ 2 * (r : ℝ) ^ 2) +
            2 * M50 * (H : ℝ) ^ 3 / ((p : ℝ) * (r : ℝ)) →
          (∑ h1 ∈ multSet H p, ∑ k1 ∈ (multSet H p).filter (fun k => h1 < k),
            ∑ h2 ∈ multSet H r, ∑ k2 ∈ (multSet H r).filter (fun k => h2 < k),
              f h1 k1 h2 k2) ≤
            2 * 2 ^ 100 * M50 * (H : ℝ) ^ 4 / ((p : ℝ) ^ 2 * (r : ℝ) ^ 2) +
            2 * M50 * (H : ℝ) ^ 3 / ((p : ℝ) * (r : ℝ)) := by
        intro f hf hle
        refine le_trans ?_ hle
        refine Finset.sum_le_sum fun h1 _ => ?_
        refine (Finset.sum_le_sum fun k1 _ => Finset.sum_le_sum fun h2 _ =>
          Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => hf _ _ _ _)).trans ?_
        exact Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          (fun _ _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hf _ _ _ _)
      let g : ℕ → ℕ → ℝ := fun x y => if x ≠ y then W50 (if x < y then y - x else x - y) else 0
      have hgnn : ∀ x y, 0 ≤ g x y := fun x y => ite_nonneg (W50_pos _).le
      have hpair_mul : ((multSet H p).card : ℝ) * (((multSet H r).card : ℝ) *
          ∑ x ∈ multSet H p, ∑ y ∈ multSet H r, g x y) ≤
          2 * 2 ^ 100 * M50 * (H : ℝ) ^ 4 / ((p : ℝ) ^ 2 * (r : ℝ) ^ 2) +
          2 * M50 * (H : ℝ) ^ 3 / ((p : ℝ) * (r : ℝ)) := by
        have hnn_sum : 0 ≤ ∑ x ∈ multSet H p, ∑ y ∈ multSet H r, g x y :=
          Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hgnn _ _
        calc
          ((multSet H p).card : ℝ) * (((multSet H r).card : ℝ) *
              ∑ x ∈ multSet H p, ∑ y ∈ multSet H r, g x y)
              ≤ ((H : ℝ) / p) * (((H : ℝ) / r) *
                  (2 * 2 ^ 100 * M50 * (H : ℝ) ^ 2 / ((p : ℝ) * (r : ℝ)) + 2 * M50 * (H : ℝ))) :=
            mul_le_mul hcp (mul_le_mul hcr hpair hnn_sum (by positivity)) (by positivity) (by positivity)
          _ = 2 * 2 ^ 100 * M50 * (H : ℝ) ^ 4 / ((p : ℝ) ^ 2 * (r : ℝ) ^ 2) +
              2 * M50 * (H : ℝ) ^ 3 / ((p : ℝ) * (r : ℝ)) := by ring
      have h4eq := sum4_const_factor (multSet H p) (multSet H r) g
      have hc1 : ∑ h1 ∈ multSet H p, ∑ k1 ∈ (multSet H p).filter (fun k => h1 < k),
          ∑ h2 ∈ multSet H r, ∑ k2 ∈ (multSet H r).filter (fun k => h2 < k), g h1 h2 ≤
          2 * 2 ^ 100 * M50 * (H : ℝ) ^ 4 / ((p : ℝ) ^ 2 * (r : ℝ) ^ 2) +
          2 * M50 * (H : ℝ) ^ 3 / ((p : ℝ) * (r : ℝ)) :=
        hcross_gen (fun h1 _ h2 _ => g h1 h2) (fun _ _ _ _ => hgnn _ _) (h4eq.1.le.trans hpair_mul)
      have hc2 : ∑ h1 ∈ multSet H p, ∑ k1 ∈ (multSet H p).filter (fun k => h1 < k),
          ∑ h2 ∈ multSet H r, ∑ k2 ∈ (multSet H r).filter (fun k => h2 < k), g h1 k2 ≤
          2 * 2 ^ 100 * M50 * (H : ℝ) ^ 4 / ((p : ℝ) ^ 2 * (r : ℝ) ^ 2) +
          2 * M50 * (H : ℝ) ^ 3 / ((p : ℝ) * (r : ℝ)) :=
        hcross_gen (fun h1 _ _ k2 => g h1 k2) (fun _ _ _ _ => hgnn _ _) (h4eq.2.1.le.trans hpair_mul)
      have hc3 : ∑ h1 ∈ multSet H p, ∑ k1 ∈ (multSet H p).filter (fun k => h1 < k),
          ∑ h2 ∈ multSet H r, ∑ k2 ∈ (multSet H r).filter (fun k => h2 < k), g k1 h2 ≤
          2 * 2 ^ 100 * M50 * (H : ℝ) ^ 4 / ((p : ℝ) ^ 2 * (r : ℝ) ^ 2) +
          2 * M50 * (H : ℝ) ^ 3 / ((p : ℝ) * (r : ℝ)) :=
        hcross_gen (fun _ k1 h2 _ => g k1 h2) (fun _ _ _ _ => hgnn _ _) (h4eq.2.2.1.le.trans hpair_mul)
      have hc4 : ∑ h1 ∈ multSet H p, ∑ k1 ∈ (multSet H p).filter (fun k => h1 < k),
          ∑ h2 ∈ multSet H r, ∑ k2 ∈ (multSet H r).filter (fun k => h2 < k), g k1 k2 ≤
          2 * 2 ^ 100 * M50 * (H : ℝ) ^ 4 / ((p : ℝ) ^ 2 * (r : ℝ) ^ 2) +
          2 * M50 * (H : ℝ) ^ 3 / ((p : ℝ) * (r : ℝ)) :=
        hcross_gen (fun _ k1 _ k2 => g k1 k2) (fun _ _ _ _ => hgnn _ _) (h4eq.2.2.2.le.trans hpair_mul)
      have hsplitW5 : ∀ h1 k1 h2 k2, W5 h1 k1 h2 k2 =
          (W50 h1 + W50 k1 + W50 (k1 - h1)) + (W50 h2 + W50 k2 + W50 (k2 - h2)) +
          g h1 h2 + g h1 k2 + g k1 h2 + g k1 k2 := fun _ _ _ _ => by
        unfold W5; dsimp only [g]; ring
      have hsum_eq :
          (3 * 2 ^ 100 * M50 * (H : ℝ) ^ 4 / ((p : ℝ) ^ 2 * (r : ℝ) ^ 2)) +
          (3 * 2 ^ 100 * M50 * (H : ℝ) ^ 4 / ((p : ℝ) ^ 2 * (r : ℝ) ^ 2)) +
          (2 * 2 ^ 100 * M50 * (H : ℝ) ^ 4 / ((p : ℝ) ^ 2 * (r : ℝ) ^ 2) +
            2 * M50 * (H : ℝ) ^ 3 / ((p : ℝ) * (r : ℝ))) +
          (2 * 2 ^ 100 * M50 * (H : ℝ) ^ 4 / ((p : ℝ) ^ 2 * (r : ℝ) ^ 2) +
            2 * M50 * (H : ℝ) ^ 3 / ((p : ℝ) * (r : ℝ))) +
          (2 * 2 ^ 100 * M50 * (H : ℝ) ^ 4 / ((p : ℝ) ^ 2 * (r : ℝ) ^ 2) +
            2 * M50 * (H : ℝ) ^ 3 / ((p : ℝ) * (r : ℝ))) +
          (2 * 2 ^ 100 * M50 * (H : ℝ) ^ 4 / ((p : ℝ) ^ 2 * (r : ℝ) ^ 2) +
            2 * M50 * (H : ℝ) ^ 3 / ((p : ℝ) * (r : ℝ))) =
          14 * 2 ^ 100 * M50 * (H : ℝ) ^ 4 / ((p : ℝ) ^ 2 * (r : ℝ) ^ 2) +
          8 * M50 * (H : ℝ) ^ 3 / ((p : ℝ) * (r : ℝ)) := by ring
      calc
        ∑ h1 ∈ multSet H p, ∑ k1 ∈ (multSet H p).filter (fun k => h1 < k),
            ∑ h2 ∈ multSet H r, ∑ k2 ∈ (multSet H r).filter (fun k => h2 < k),
              W5 h1 k1 h2 k2
            = (∑ h1 ∈ multSet H p, ∑ k1 ∈ (multSet H p).filter (fun k => h1 < k),
                ∑ _h2 ∈ multSet H r, ∑ _k2 ∈ (multSet H r).filter (fun k => _h2 < k),
                  (W50 h1 + W50 k1 + W50 (k1 - h1))) +
              (∑ h1 ∈ multSet H p, ∑ _k1 ∈ (multSet H p).filter (fun k => h1 < k),
                ∑ h2 ∈ multSet H r, ∑ k2 ∈ (multSet H r).filter (fun k => h2 < k),
                  (W50 h2 + W50 k2 + W50 (k2 - h2))) +
              (∑ h1 ∈ multSet H p, ∑ k1 ∈ (multSet H p).filter (fun k => h1 < k),
                ∑ h2 ∈ multSet H r, ∑ k2 ∈ (multSet H r).filter (fun k => h2 < k), g h1 h2) +
              (∑ h1 ∈ multSet H p, ∑ k1 ∈ (multSet H p).filter (fun k => h1 < k),
                ∑ h2 ∈ multSet H r, ∑ k2 ∈ (multSet H r).filter (fun k => h2 < k), g h1 k2) +
              (∑ h1 ∈ multSet H p, ∑ k1 ∈ (multSet H p).filter (fun k => h1 < k),
                ∑ h2 ∈ multSet H r, ∑ k2 ∈ (multSet H r).filter (fun k => h2 < k), g k1 h2) +
              (∑ h1 ∈ multSet H p, ∑ k1 ∈ (multSet H p).filter (fun k => h1 < k),
                ∑ h2 ∈ multSet H r, ∑ k2 ∈ (multSet H r).filter (fun k => h2 < k), g k1 k2) := by
          simp_rw [hsplitW5, Finset.sum_add_distrib]
        _ ≤ _ := add_le_add (add_le_add (add_le_add (add_le_add (add_le_add h1_side h2_side) hc1) hc2) hc3) hc4
        _ = _ := hsum_eq
    calc
      ∑ h1 ∈ multSet H p, ∑ k1 ∈ (multSet H p).filter (fun k => h1 < k),
          ∑ h2 ∈ multSet H r, ∑ k2 ∈ (multSet H r).filter (fun k => h2 < k),
            (if ({0, h1, k1, h2, k2} : Finset ℕ).card = 5 then
              ((cluster X {0, h1, k1, h2, k2}).card : ℝ) else 0)
          ≤ ∑ h1 ∈ multSet H p, ∑ k1 ∈ (multSet H p).filter (fun k => h1 < k),
              ∑ h2 ∈ multSet H r, ∑ k2 ∈ (multSet H r).filter (fun k => h2 < k),
                (2 * K5 * nP X / (Real.log X) ^ 4) * W5 h1 k1 h2 k2 := by
        refine Finset.sum_le_sum fun h1 hh1 => Finset.sum_le_sum fun k1 hk1 =>
          Finset.sum_le_sum fun h2 hh2 => Finset.sum_le_sum fun k2 hk2 => ?_
        split_ifs with hc5
        · exact hcl5 h1 k1 h2 k2 (mem_Ioc.mp (mem_filter.mp hh1).1).1 (mem_filter.mp hk1).2
            (mem_Ioc.mp (mem_filter.mp hh2).1).1 (mem_filter.mp hk2).2 hc5
        · exact mul_nonneg (by have := K5pos; have := hg.npos; have := hg.lp; positivity)
            (W5_nonneg h1 k1 h2 k2)
      _ = (2 * K5 * nP X / (Real.log X) ^ 4) *
          ∑ h1 ∈ multSet H p, ∑ k1 ∈ (multSet H p).filter (fun k => h1 < k),
            ∑ h2 ∈ multSet H r, ∑ k2 ∈ (multSet H r).filter (fun k => h2 < k),
              W5 h1 k1 h2 k2 := by
        simp_rw [← Finset.mul_sum]
      _ ≤ (2 * K5 * nP X / (Real.log X) ^ 4) *
          (14 * 2 ^ 100 * M50 * (H : ℝ) ^ 4 / ((p : ℝ) ^ 2 * (r : ℝ) ^ 2) +
           8 * M50 * (H : ℝ) ^ 3 / ((p : ℝ) * (r : ℝ))) :=
        mul_le_mul_of_nonneg_left hW5_sum (by have := K5pos; have := hg.npos; have := hg.lp; positivity)
  have hsum_sq : ∑ p ∈ Iset H, ∑ r ∈ Iset H, (1 : ℝ) / ((p : ℝ) ^ 2 * (r : ℝ) ^ 2) ≤ Z2 ^ 2 := by
    have heq : ∑ p ∈ Iset H, ∑ r ∈ Iset H, (1 : ℝ) / ((p : ℝ) ^ 2 * (r : ℝ) ^ 2) =
        (∑ p ∈ Iset H, 1 / (p : ℝ) ^ 2) ^ 2 := by
      rw [sq, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun r _ => by ring
    rw [heq]
    exact pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity) (sum_inv_sq_Iset H) 2
  have hsum_J2 : ∑ p ∈ Iset H, ∑ r ∈ Iset H, (1 : ℝ) / ((p : ℝ) * (r : ℝ)) ≤ 25 * (H : ℝ) := by
    have heq : ∑ p ∈ Iset H, ∑ r ∈ Iset H, (1 : ℝ) / ((p : ℝ) * (r : ℝ)) = (Jval H) ^ 2 := by
      unfold Jval; rw [sq, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun r _ => by ring
    rw [heq]
    exact Jval_sq_le hg.h2
  calc
    ∑ p ∈ Iset H, ∑ r ∈ Iset H,
        ∑ h1 ∈ multSet H p, ∑ k1 ∈ (multSet H p).filter (fun k => h1 < k),
          ∑ h2 ∈ multSet H r, ∑ k2 ∈ (multSet H r).filter (fun k => h2 < k),
            (if ({0, h1, k1, h2, k2} : Finset ℕ).card = 5 then
              ((cluster X {0, h1, k1, h2, k2}).card : ℝ) else 0)
        ≤ ∑ p ∈ Iset H, ∑ r ∈ Iset H,
            (2 * K5 * nP X / (Real.log X) ^ 4) *
              (14 * 2 ^ 100 * M50 * (H : ℝ) ^ 4 / ((p : ℝ) ^ 2 * (r : ℝ) ^ 2) +
               8 * M50 * (H : ℝ) ^ 3 / ((p : ℝ) * (r : ℝ))) :=
      Finset.sum_le_sum fun p hp => Finset.sum_le_sum fun r hr => hpr_bd p hp r hr
    _ = (2 * K5 * nP X / (Real.log X) ^ 4) *
        ((14 * 2 ^ 100 * M50 * (H : ℝ) ^ 4) *
            (∑ p ∈ Iset H, ∑ r ∈ Iset H, (1 : ℝ) / ((p : ℝ) ^ 2 * (r : ℝ) ^ 2)) +
         (8 * M50 * (H : ℝ) ^ 3) *
            (∑ p ∈ Iset H, ∑ r ∈ Iset H, (1 : ℝ) / ((p : ℝ) * (r : ℝ)))) := by
      rw [mul_add]
      simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun r _ => by ring
    _ ≤ (2 * K5 * nP X / (Real.log X) ^ 4) *
        ((14 * 2 ^ 100 * M50 * (H : ℝ) ^ 4) * Z2 ^ 2 +
         (8 * M50 * (H : ℝ) ^ 3) * (25 * (H : ℝ))) := by
      refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_)
        (by have := K5pos; have := hg.npos; have := hg.lp; positivity)
      · exact mul_le_mul_of_nonneg_left hsum_sq (by have := M50_pos; positivity)
      · exact mul_le_mul_of_nonneg_left hsum_J2 (by have := M50_pos; positivity)
    _ = ((28 * 2 ^ 100 * Z2 ^ 2 + 400) * K5 * M50 * nP X) * ((H : ℝ) / Real.log X) ^ 4 := by ring
    _ ≤ ((28 * 2 ^ 100 * Z2 ^ 2 + 400) * K5 * M50 * nP X) * t ^ 4 := by
      have hHt : ((H : ℝ) / Real.log X) ^ 4 ≤ t ^ 4 :=
        pow_le_pow_left₀ (by have := hg.lp; positivity) ((div_le_iff₀ hg.lp).mpr hg.hle) 4
      exact mul_le_mul_of_nonneg_left hHt
        (by have := K5pos; have := M50_pos; have := hg.npos; positivity)
    _ = (28 * 2 ^ 100 * Z2 ^ 2 + 400) * K5 * M50 * t ^ 4 * nP X := by ring

def C_B (t : ℝ) : ℝ :=
  2 * (6 * 2 ^ 100 * K5 * M50 * (Z2 + Z2 ^ 2) * t ^ 2 +
       88 * 2 ^ 100 * K5 * M50 * (Z2 + Z2 ^ 2) * t ^ 3 +
       (28 * 2 ^ 100 * Z2 ^ 2 + 400) * K5 * M50 * t ^ 4)

lemma C_B_pos {t : ℝ} (ht : 0 < t) : 0 < C_B t := by
  unfold C_B
  have := K5pos; have := M50_pos; have := Z2_nonneg
  positivity

theorem sum_E_sq_le {X H : ℕ} {t : ℝ} (hg : Good5 X H t) :
    ∑ q ∈ Pset X, (E_ub X H q) ^ 2 ≤ C_B t * nP X * Jval H := by
  rw [sum_E_ub_sq_eq]
  have hsplit : ∀ h1 ∈ Ioc 0 H, ∀ k1 ∈ Ioc 0 H, h1 < k1 →
      ∀ h2 ∈ Ioc 0 H, ∀ k2 ∈ Ioc 0 H, h2 < k2 →
      ((cluster X {0, h1, k1, h2, k2}).card : ℝ) ≤
        (if h1 = h2 ∧ k1 = k2 then ((cluster X {0, h1, k1, h2, k2}).card : ℝ) else 0) +
        (if ({0, h1, k1, h2, k2} : Finset ℕ).card = 4 then
          ((cluster X {0, h1, k1, h2, k2}).card : ℝ) else 0) +
        (if ({0, h1, k1, h2, k2} : Finset ℕ).card = 5 then
          ((cluster X {0, h1, k1, h2, k2}).card : ℝ) else 0) := by
    intro h1 hh1 k1 hk1 h1k1 h2 hh2 k2 hk2 h2k2
    have h10 := (mem_Ioc.mp hh1).1
    have h20 := (mem_Ioc.mp hh2).1
    have hge3 : 3 ≤ ({0, h1, k1, h2, k2} : Finset ℕ).card := by
      have hsub : ({0, h1, k1} : Finset ℕ) ⊆ {0, h1, k1, h2, k2} := by
        intro x hx; simp only [mem_insert, mem_singleton] at hx ⊢; tauto
      have h3 : ({0, h1, k1} : Finset ℕ).card = 3 := by
        rw [card_insert_of_notMem (by simp; omega), card_pair (by omega)]
      exact h3 ▸ card_le_card hsub
    have hle5 : ({0, h1, k1, h2, k2} : Finset ℕ).card ≤ 5 := by
      have hc1 := card_insert_le 0 {h1, k1, h2, k2}
      have hc2 := card_insert_le h1 {k1, h2, k2}
      have hc3 := card_insert_le k1 {h2, k2}
      have hc4 := card_insert_le h2 {k2}
      have hc5 : ({k2} : Finset ℕ).card = 1 := card_singleton k2
      omega
    have hnn1 : 0 ≤ if h1 = h2 ∧ k1 = k2 then ((cluster X {0, h1, k1, h2, k2}).card : ℝ) else 0 :=
      ite_nonneg (Nat.cast_nonneg _)
    have hnn2 : 0 ≤ if ({0, h1, k1, h2, k2} : Finset ℕ).card = 4 then
        ((cluster X {0, h1, k1, h2, k2}).card : ℝ) else 0 := ite_nonneg (Nat.cast_nonneg _)
    have hnn3 : 0 ≤ if ({0, h1, k1, h2, k2} : Finset ℕ).card = 5 then
        ((cluster X {0, h1, k1, h2, k2}).card : ℝ) else 0 := ite_nonneg (Nat.cast_nonneg _)
    by_cases hc4 : ({0, h1, k1, h2, k2} : Finset ℕ).card = 4
    · rw [ite_eq_left hc4]; linarith
    · by_cases hc5 : ({0, h1, k1, h2, k2} : Finset ℕ).card = 5
      · rw [ite_eq_left hc5]; linarith
      · have hc3 : ({0, h1, k1, h2, k2} : Finset ℕ).card = 3 := by omega
        have heq3 : ({0, h1, k1} : Finset ℕ) = {0, h1, k1, h2, k2} := by
          refine eq_of_subset_of_card_le ?_ ?_
          · intro x hx; simp only [mem_insert, mem_singleton] at hx ⊢; tauto
          · rw [hc3, card_insert_of_notMem (by simp; omega), card_pair (by omega)]
        have hh2_mem : h2 ∈ ({0, h1, k1} : Finset ℕ) := by rw [heq3]; simp
        have hk2_mem : k2 ∈ ({0, h1, k1} : Finset ℕ) := by rw [heq3]; simp
        simp only [mem_insert, mem_singleton] at hh2_mem hk2_mem
        have hpair_eq : h1 = h2 ∧ k1 = k2 := by omega
        rw [ite_eq_left hpair_eq]; linarith
  have hsum_split :
      ∑ p ∈ Iset H, ∑ r ∈ Iset H,
        ∑ h1 ∈ multSet H p, ∑ k1 ∈ (multSet H p).filter (fun k => h1 < k),
          ∑ h2 ∈ multSet H r, ∑ k2 ∈ (multSet H r).filter (fun k => h2 < k),
            ((cluster X {0, h1, k1, h2, k2}).card : ℝ) ≤
      (∑ p ∈ Iset H, ∑ r ∈ Iset H,
        ∑ h1 ∈ multSet H p, ∑ k1 ∈ (multSet H p).filter (fun k => h1 < k),
          ∑ h2 ∈ multSet H r, ∑ k2 ∈ (multSet H r).filter (fun k => h2 < k),
            if h1 = h2 ∧ k1 = k2 then ((cluster X {0, h1, k1, h2, k2}).card : ℝ) else 0) +
      (∑ p ∈ Iset H, ∑ r ∈ Iset H,
        ∑ h1 ∈ multSet H p, ∑ k1 ∈ (multSet H p).filter (fun k => h1 < k),
          ∑ h2 ∈ multSet H r, ∑ k2 ∈ (multSet H r).filter (fun k => h2 < k),
            if ({0, h1, k1, h2, k2} : Finset ℕ).card = 4 then
              ((cluster X {0, h1, k1, h2, k2}).card : ℝ) else 0) +
      (∑ p ∈ Iset H, ∑ r ∈ Iset H,
        ∑ h1 ∈ multSet H p, ∑ k1 ∈ (multSet H p).filter (fun k => h1 < k),
          ∑ h2 ∈ multSet H r, ∑ k2 ∈ (multSet H r).filter (fun k => h2 < k),
            if ({0, h1, k1, h2, k2} : Finset ℕ).card = 5 then
              ((cluster X {0, h1, k1, h2, k2}).card : ℝ) else 0) := by
    simp_rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun r _ =>
      Finset.sum_le_sum fun h1 hh1 => Finset.sum_le_sum fun k1 hk1 =>
        Finset.sum_le_sum fun h2 hh2 => Finset.sum_le_sum fun k2 hk2 =>
          hsplit h1 (mem_filter.mp hh1).1 k1 (mem_filter.mp (mem_filter.mp hk1).1).1
            (mem_filter.mp hk1).2 h2 (mem_filter.mp hh2).1 k2
            (mem_filter.mp (mem_filter.mp hk2).1).1 (mem_filter.mp hk2).2
  have htot := hsum_split.trans (add_le_add (add_le_add (case3_bound hg) (case4_bound hg)) (case5_bound hg))
  have hJ : (1 : ℝ) ≤ 2 * Jval H := by linarith [Jval_ge_half hg.h2]
  have hR_nn : 0 ≤ (6 * 2 ^ 100 * K5 * M50 * (Z2 + Z2 ^ 2) * t ^ 2 +
       88 * 2 ^ 100 * K5 * M50 * (Z2 + Z2 ^ 2) * t ^ 3 +
       (28 * 2 ^ 100 * Z2 ^ 2 + 400) * K5 * M50 * t ^ 4) * nP X := by
    have := K5pos; have := M50_pos; have := Z2_nonneg; have := hg.tp; have := hg.npos; positivity
  have hmul := le_mul_of_one_le_right hR_nn hJ
  unfold C_B
  linarith

end
end Pf09
