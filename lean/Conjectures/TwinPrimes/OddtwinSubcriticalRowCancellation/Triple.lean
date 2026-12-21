import Conjectures.TwinPrimes.OddtwinSubcriticalRowCancellation.RowDefs
import Conjectures.Goldbach.DswCubic.Prop26Bridge

namespace SubRow

open Finset Hat SubRectSelected EightSecondProof
open scoped Classical

private lemma sum_singles {α : Type} [Fintype α] [DecidableEq α] (f : Finset α → ℝ)
    (hf : ∀ S, S.card ≠ 1 → f S = 0) : ∑ S, f S = ∑ x : α, f {x} := by
  let e : α → Finset α := fun x => {x}
  calc
    _ = ∑ S ∈ univ.image e, f S := by
      symm
      refine sum_subset (subset_univ _) fun S _ hs => hf S ?_
      intro h
      obtain ⟨x, rfl⟩ := card_eq_one.mp h
      exact hs (mem_image.mpr ⟨x, mem_univ x, rfl⟩)
    _ = _ := sum_image (show Function.Injective e by
      intro x y h
      simpa only [e, singleton_inj] using h).injOn

private lemma lower_mass (n : ℕ) (m : Multiset ℕ) (hmin : ∀ j ∈ m, 1/4 < (j : ℝ)/n)
    (S : Finset ↥(mLabels m)) (hs : S.Nonempty) :
    (S.card : ℝ) * (1/4) < mass n m S := by
  calc
    _ = ∑ _x ∈ S, (1/4 : ℝ) := by rw [sum_const, nsmul_eq_mul]
    _ < mass n m S := by
      unfold mass
      refine sum_lt_sum_of_nonempty hs fun x _ => ?_
      exact hmin x.1.1 (Multiset.count_pos.mp
        ((Nat.zero_le _).trans_lt ((mem_mLabels m x.1).mp x.2)))

private lemma card_one (n : ℕ) (m : Multiset ℕ) (hmin : ∀ j ∈ m, 1/4 < (j : ℝ)/n)
    (S : Finset ↥(mLabels m)) (hs : mass n m S ∈ total) : S.card = 1 := by
  have hne : S.Nonempty := by
    apply nonempty_iff_ne_empty.mpr
    intro he
    have hlo : 6/25 ≤ mass n m S := hs.1
    rw [he] at hlo
    norm_num [mass] at hlo
  have hlt := lower_mass n m hmin S hne
  have hhi : mass n m S ≤ 1/2 := hs.2
  have htwo : (S.card : ℝ) < 2 := by linarith only [hlt, hhi]
  have htwo' : S.card < 2 := by exact_mod_cast htwo
  have := card_pos.mpr hne
  omega

private lemma mass_total (n : ℕ) (hn : 0 < n) (m : Multiset ℕ) (hm : m.sum = n)
    (S : Finset ↥(mLabels m)) : mass n m Sᶜ + mass n m S = 1 := by
  unfold mass
  rw [sum_compl_add_sum]
  exact DswCubicOT.RoughDiscrepancy.sum_partWeight hn hm

private lemma other_card (n : ℕ) (hn : 0 < n) (m : Multiset ℕ) (hm : m.sum = n)
    (hmin : ∀ j ∈ m, 1/4 < (j : ℝ)/n) (hc : m.card ≠ 3)
    (S : Finset ↥(mLabels m)) (hs : mass n m S ∈ total) : Sᶜ.card = 1 := by
  have hS := card_one n m hmin S hs
  have ht := mass_total n hn m hm S
  have hhi : mass n m S ≤ 1/2 := hs.2
  have hne : Sᶜ.Nonempty := by
    apply nonempty_iff_ne_empty.mpr
    intro he
    rw [he, show mass n m ∅ = 0 by simp [mass]] at ht
    linarith only [ht, hhi]
  have hpos := card_pos.mpr hne
  have hl := lower_mass n m hmin S (card_pos.mp (by omega))
  rw [hS, Nat.cast_one] at hl
  have hr := lower_mass n m hmin Sᶜ hne
  have hthree : (Sᶜ.card : ℝ) < 3 := by linarith only [hl, hr, ht]
  have hthree' : Sᶜ.card < 3 := by exact_mod_cast hthree
  have he : Sᶜ.card = m.card - 1 := by
    rw [card_compl, Fintype.card_coe, card_mLabels, hS]
  omega

set_option maxHeartbeats 800000 in
set_option maxRecDepth 8192 in
lemma triple (n : ℕ) (hn : 0 < n) (m : Multiset ℕ) (hm : m.sum = n)
    (hmin : ∀ j ∈ m, 1/4 < (j : ℝ)/n) :
    marks total n m = sel (selWt total) (1/2) n m := by
  unfold marks raw sel
  by_cases hc : m.card = 3
  · rw [← sub_eq_zero, ← sum_sub_distrib]
    rw [sum_singles]
    · trans ∑ x : ↥(mLabels m), 2 * ((x.1.1 : ℝ)/n - 1/3)
      · refine sum_congr rfl fun x _ => ?_
        let S : Finset ↥(mLabels m) := {x}
        have hS : S.card = 1 := card_singleton _
        have hC : Sᶜ.card = 2 := by
          rw [card_compl, Fintype.card_coe, card_mLabels, hc, hS]
        have hl := lower_mass n m hmin S (card_pos.mp (by omega))
        have hr := lower_mass n m hmin Sᶜ (card_pos.mp (by omega))
        rw [hS, Nat.cast_one] at hl
        rw [hC, Nat.cast_ofNat] at hr
        have ht := mass_total n hn m hm S
        have hlt : mass n m S < 1/2 := by linarith only [ht, hr]
        have hin : mass n m S ∈ total := ⟨by linarith only [hl], hlt.le⟩
        dsimp only [S] at hS hC hlt hin
        rw [ite_eq_left hin, ite_eq_left hlt.le, selWt, ite_eq_left hin,
          center, ite_eq_right hlt.ne, hS, hC, mass, sum_singleton]
        ring
      · have hsum : ∑ x : ↥(mLabels m), (x.1.1 : ℝ) / n = 1 :=
          DswCubicOT.RoughDiscrepancy.sum_partWeight hn hm
        rw [← mul_sum, sum_sub_distrib, hsum, sum_const, nsmul_eq_mul, card_univ,
          Fintype.card_coe, card_mLabels, hc]
        norm_num
    · intro S hS
      have hnot : mass n m S ∉ total := fun h => hS (card_one n m hmin S h)
      simp only [selWt, ite_eq_right hnot, mul_zero, ite_self, sub_zero]
  · refine sum_congr rfl fun S _ => ?_
    by_cases hs : mass n m S ∈ total
    · have hhi : mass n m S ≤ 1/2 := hs.2
      rw [ite_eq_left hs, ite_eq_left hhi, selWt, ite_eq_left hs,
        card_one n m hmin S hs, other_card n hn m hm hmin hc S hs, mul_comm]
    · simp only [selWt, ite_eq_right hs, mul_zero, ite_self]

end SubRow
