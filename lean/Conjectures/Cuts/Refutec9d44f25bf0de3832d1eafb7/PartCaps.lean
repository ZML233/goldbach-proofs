import Conjectures.Cuts.Refutec9d44f25bf0de3832d1eafb7.MxCounting
noncomputable section
open Finset Filter
open scoped Classical
namespace Mx

private theorem capSmallCard {Y A B P Q : ℕ} (s : Scale Y A B P Q) :
    (smallA A).card ≤ Y^1598 := by
  have h4 : 4 ≤ Y := le_trans (by decide) s.big
  calc
    (smallA A).card ≤ 4 * A := by
      rw [smallA, Nat.card_Ioc]
      exact Nat.sub_le _ _
    _ ≤ Y * Y^1597 := Nat.mul_le_mul h4 s.ah
    _ = Y^1598 := by rw [← pow_succ']

private theorem capDCard {Y A B P Q b c e f h : ℕ} (s : Scale Y A B P Q) :
    (validD B b c e f h).card ≤ Y^1600 := by
  have h4 : 4 ≤ Y := le_trans (by decide) s.big
  calc
    (validD B b c e f h).card ≤ (pr B).card := card_filter_le _ _
    _ ≤ (Ioc B (4 * B)).card := card_filter_le _ _
    _ ≤ 4 * B := by
      rw [Nat.card_Ioc]
      exact Nat.sub_le _ _
    _ ≤ Y * Y^1599 := Nat.mul_le_mul h4 s.bh
    _ = Y^1600 := by rw [← pow_succ']

private theorem capPieces {Y A b c e f h d : ℕ}
    (hg : (smallA A).card ≤ Y^1598)
    (hp : (subD Y b c e f h d).card ≤ Y)
    {u : ℝ} (hu : 0 ≤ u)
    (hbound : ∀ g, ∀ p ∈ subD Y b c e f h d,
      ((possibilities Y A b c e f h d g p).card : ℝ) ≤ u) :
    (pieces Y A b c e f h d : ℝ) ≤ (Y : ℝ)^1599 * u := by
  unfold pieces
  rw [Nat.cast_sum]
  calc
    _ ≤ (smallA A).card • ((Y : ℝ) * u) := by
      apply sum_le_card_nsmul
      intro g _
      rw [Nat.cast_sum]
      refine (sum_le_card_nsmul _ _ u (hbound g)).trans ?_
      rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hp) hu
    _ ≤ (Y : ℝ)^1598 * ((Y : ℝ) * u) := by
      rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hg) (by positivity)
    _ = (Y : ℝ)^1599 * u := by rw [← mul_assoc, ← pow_succ]

private theorem capCrude {Y A b c e f h : ℕ} {S : Finset ℕ}
    (hg : (smallA A).card ≤ Y^1598)
    (hp : ∀ d ∈ S, (subD Y b c e f h d).card ≤ Y) :
    ∑ d ∈ S, pieces Y A b c e f h d ≤ S.card * Y^3197 := by
  refine (sum_le_card_nsmul _ _ (Y^3197) ?_).trans (by simp)
  intro d hd
  have hpiece := capPieces hg (hp d hd) (u := (Y : ℝ)^1598) (by positivity) (by
    intro g p _
    have hcard : (possibilities Y A b c e f h d g p).card ≤ Y^1598 :=
      (card_filter_le _ _).trans hg
    exact_mod_cast hcard)
  rw [← pow_add, show 1599 + 1598 = (3197 : ℕ) from rfl] at hpiece
  exact_mod_cast hpiece

private theorem capHarmonic {Y A B P Q : ℕ} (s : Scale Y A B P Q)
    {u : ℝ} (hu : 0 ≤ u) (hs : u * ((A : ℝ) * B) ≤ (Y : ℝ)^2) :
    (Y : ℝ)^4801 * u ≤ (Y : ℝ)^1609 := by
  have hab : (Y : ℝ)^(1596 + 1598) ≤ (A : ℝ) * B := by
    rw [pow_add]
    exact_mod_cast Nat.mul_le_mul s.al s.bl
  calc
    (Y : ℝ)^4801 * u = (Y : ℝ)^1607 * (u * (Y : ℝ)^(1596 + 1598)) := by
      rw [mul_comm u, ← mul_assoc, ← pow_add]
    _ ≤ (Y : ℝ)^1607 * (Y : ℝ)^2 :=
      mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hab hu).trans hs)
        (by positivity)
    _ = (Y : ℝ)^1609 := (pow_add _ 1607 2).symm

private theorem capSumBound {Y F : ℕ} {S : Finset ℕ}
    (hY : 17 ≤ Y) (hF : 1 ≤ F) (hS : S.card ≤ Y^1600)
    {u : ℕ → ℝ} (hs : (Y : ℝ)^4801 * (∑ d ∈ S, u d) ≤ (Y : ℝ)^1609)
    {v : ℕ → ℕ}
    (hv : ∀ d ∈ S, (v d : ℝ) ≤ (Y : ℝ)^1599 * (1 + 16 * (Y : ℝ)^4801 * F * u d)) :
    ∑ d ∈ S, v d ≤ Y^3209 * F := by
  have h1 : 1 ≤ Y := le_trans (by decide) hY
  have hcard : (S.card : ℝ) ≤ (Y : ℝ)^1609 * F := by
    have hc : S.card ≤ Y^1609 :=
      hS.trans (pow_le_pow_right₀ h1 (by decide : (1600 : ℕ) ≤ 1609))
    exact_mod_cast (show S.card ≤ Y^1609 * F from
      hc.trans (Nat.le_mul_of_pos_right _ hF))
  have ht : 16 * (Y : ℝ)^4801 * F * (∑ d ∈ S, u d) ≤
      16 * ((Y : ℝ)^1609 * F) := by
    rw [mul_right_comm _ (F : ℝ), mul_assoc 16, mul_assoc 16]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hs (by positivity)) (by positivity)
  have htotal : (S.card : ℝ) + 16 * (Y : ℝ)^4801 * F * (∑ d ∈ S, u d) ≤
      (Y : ℝ)^1610 * F := by
    calc
      _ ≤ (Y : ℝ)^1609 * F + 16 * ((Y : ℝ)^1609 * F) := add_le_add hcard ht
      _ = 17 * ((Y : ℝ)^1609 * F) := by
        rw [show (17 : ℝ) = 1 + 16 by norm_num, add_mul, one_mul]
      _ ≤ (Y : ℝ) * ((Y : ℝ)^1609 * F) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hY) (by positivity)
      _ = (Y : ℝ)^1610 * F := by rw [← mul_assoc, ← pow_succ']
  have hsum := sum_le_sum hv
  rw [← Nat.cast_sum, ← mul_sum, sum_add_distrib, ← mul_sum, sum_const,
    nsmul_eq_mul, mul_one] at hsum
  have hr := hsum.trans (mul_le_mul_of_nonneg_left htotal (by positivity))
  rw [← mul_assoc, ← pow_add, show 1599 + 1610 = (3209 : ℕ) from rfl] at hr
  exact_mod_cast hr

private theorem capAbsorb {Y F : ℕ} (hY : 2 ≤ Y) (hF : 1 ≤ F) :
    Y^3209 * F + (Y + 1) * Y^3197 ≤ Y^3216 * F := by
  have h1 : 1 ≤ Y := le_trans (by decide) hY
  have he : Y + 1 ≤ Y^2 := by
    rw [sq]
    exact (Nat.add_le_add_left h1 Y).trans (by
      rw [← two_mul]
      exact Nat.mul_le_mul_right _ hY)
  have hx : (Y + 1) * Y^3197 ≤ Y^3209 * F := by
    calc
      _ ≤ Y^2 * Y^3197 := Nat.mul_le_mul_right _ he
      _ = Y^3199 := by rw [← pow_add]
      _ ≤ Y^3209 := pow_le_pow_right₀ h1 (by decide : (3199 : ℕ) ≤ 3209)
      _ ≤ Y^3209 * F := Nat.le_mul_of_pos_right _ hF
  calc
    _ ≤ Y^3209 * F + Y^3209 * F := Nat.add_le_add_left hx _
    _ = 2 * (Y^3209 * F) := (two_mul _).symm
    _ ≤ Y^7 * (Y^3209 * F) := Nat.mul_le_mul_right _
      (hY.trans (Nat.le_self_pow (by decide : (7 : ℕ) ≠ 0) Y))
    _ = Y^3216 * F := by rw [← mul_assoc, ← pow_add]

theorem capBound (ha : harmonicGoal) (hx : exceptionalGoal) (hp : possibleBoundGoal)
    {Y A B P Q : ℕ} (s : Scale Y A B P Q) {b c e f h : ℕ}
    (hb : b ∈ pr B) (hc : c ∈ smallA A) (he : e ∈ smallA A) (hf : f ∈ pr B)
    (hh : h ∈ pr B)
    (dvlim : ∀ n : ℕ, 0 < n → n ≤ Y^5000 → n.divisors.card ≤ Y) :
    caps Y A B b c e f h ≤ Y^3216 * factor c e f h + (if b = h then Y^4800 else 0) := by
  unfold caps
  by_cases hhf : h ≠ f
  case neg =>
    rw [ite_eq_right hhf]
    exact Nat.zero_le _
  rw [ite_eq_left hhf]
  obtain ⟨hex, hsub⟩ := hx s hb hc he hf hh hhf dvlim
  have hsmall := capSmallCard s
  let D := validD B b c e f h
  have hD : D.card ≤ Y^1600 := capDCard s
  have hY : 17 ≤ Y := le_trans (by decide) s.big
  by_cases hbh : b = h
  · rw [ite_eq_left hbh]
    calc
      _ ≤ D.card * Y^3197 := capCrude hsmall hsub
      _ ≤ Y^1600 * Y^3197 := Nat.mul_le_mul_right _ hD
      _ = Y^4797 := by rw [← pow_add]
      _ ≤ Y^4800 := pow_le_pow_right₀ (le_trans (by decide : 1 ≤ 17) hY)
        (by decide : (4797 : ℕ) ≤ 4800)
      _ ≤ _ := Nat.le_add_left _ _
  rw [ite_eq_right hbh, add_zero]
  have hepos : 0 < e := lt_of_le_of_lt (Nat.zero_le A) (mem_Ioc.mp he).1
  have hF : 1 ≤ factor c e f h :=
    Nat.mul_pos (Nat.gcd_pos_of_pos_right _ hepos) (Nat.gcd_pos_of_pos_right _ hepos)
  obtain ⟨d₀, hsum⟩ := ha s hb hc he hf hh
  let exceptional := insert d₀ (D.filter fun d => d ∣ (rr b c e f h d).natAbs)
  let bad := D ∩ exceptional
  let good := D \ bad
  have hbad : bad ⊆ D := inter_subset_left
  have hbadCard : bad.card ≤ Y + 1 := by
    calc
      _ ≤ exceptional.card := card_le_card inter_subset_right
      _ ≤ _ := (card_insert_le _ _).trans (Nat.add_le_add_right hex 1)
  have hbadSum : ∑ d ∈ bad, pieces Y A b c e f h d ≤ (Y + 1) * Y^3197 :=
    (capCrude hsmall (fun d hd => hsub d (hbad hd))).trans
      (Nat.mul_le_mul_right _ hbadCard)
  have hgood : ∀ d ∈ good, d ∈ D.erase d₀ ∧ ¬ d ∣ (rr b c e f h d).natAbs := by
    intro d hd
    obtain ⟨hdD, hnot⟩ := mem_sdiff.mp hd
    have hn : d ∉ exceptional := fun hm => hnot (mem_inter.mpr ⟨hdD, hm⟩)
    unfold exceptional at hn
    rw [mem_insert, not_or] at hn
    exact ⟨mem_erase.mpr ⟨hn.1, hdD⟩, fun hdv => hn.2 (mem_filter.mpr ⟨hdD, hdv⟩)⟩
  let u := fun d => 1 / ((rr b c e f h d).natAbs : ℝ)
  have hu : ∀ d, 0 ≤ u d := by
    intro d
    unfold u
    positivity
  have hs : (Y : ℝ)^4801 * (∑ d ∈ good, u d) ≤ (Y : ℝ)^1609 := by
    apply capHarmonic s (sum_nonneg fun d _ => hu d)
    have hle : ∑ d ∈ good, u d ≤ ∑ d ∈ D.erase d₀, u d :=
      sum_le_sum_of_subset_of_nonneg (fun d hd => (hgood d hd).1) (fun d _ _ => hu d)
    exact (mul_le_mul_of_nonneg_right hle (by positivity)).trans hsum
  have hgoodSum : ∑ d ∈ good, pieces Y A b c e f h d ≤ Y^3209 * factor c e f h := by
    have hcard : good.card ≤ Y^1600 := (card_le_card sdiff_subset).trans hD
    apply capSumBound hY hF hcard hs
    intro d hd
    have hdD : d ∈ D := (mem_sdiff.mp hd).1
    apply capPieces hsmall (hsub d hdD) (by
      have := hu d
      positivity)
    intro g p hp'
    unfold u
    rw [mul_one_div]
    exact hp s hb hc he hf hh hdD hp' hbh hhf (hgood d hd).2
  rw [← sum_sdiff hbad]
  exact (Nat.add_le_add hgoodSum hbadSum).trans (capAbsorb (le_trans (by decide) hY) hF)

end Mx
