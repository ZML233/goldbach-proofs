import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

import Mathlib.Tactic.Push

open Finset

theorem Conjectures.Goldbach.Hpz31mFour : (by
  classical
  exact
    ∀ (S : Finset ℕ) (w : ℕ → ℚ) (k : ℕ), (∀ x ∈ S, 0 ≤ w x) →
      ∃ v : ℕ → ℚ, (∀ x ∈ S, 0 ≤ v x ∧ (w x = 0 → v x = 0)) ∧
        (S.filter fun x => 0 < v x).card ≤ 4 ∧
        (∀ j : ℕ, j ≤ 3 → (∑ x ∈ S, v x * (x : ℚ)^j) = ∑ x ∈ S, w x * (x : ℚ)^j) ∧
        (∑ x ∈ S.filter (fun x => x ≤ k), v x) ≤ ∑ x ∈ S.filter (fun x => x ≤ k), w x) := by
  classical
  intro S w k hw
  let L := S.filter (fun x => x ≤ k)
  let supp (v : ℕ → ℚ) := S.filter (fun x => 0 < v x)
  let ok (v : ℕ → ℚ) :=
    (∀ x ∈ S, 0 ≤ v x ∧ (w x = 0 → v x = 0)) ∧
    (∀ j : ℕ, j ≤ 3 → (∑ x ∈ S, v x * (x : ℚ)^j) = ∑ x ∈ S, w x * (x : ℚ)^j) ∧
    (∑ x ∈ L, v x) ≤ ∑ x ∈ L, w x
  have hex : ∃ n : ℕ, ∃ v, ok v ∧ (supp v).card = n :=
    ⟨_,w,⟨fun x hx => ⟨hw x hx,id⟩,fun _ _ => rfl,le_rfl⟩,rfl⟩
  obtain ⟨v,hv,hcard⟩ := Nat.find_spec hex
  refine ⟨v,hv.1,?_,hv.2⟩
  let T := supp v
  change T.card ≤ 4
  by_contra! hbig
  let V (x : ℕ) (j : Fin 4) := (x : ℚ)^j.val
  have hdep : ¬ LinearIndepOn ℚ V (T : Set ℕ) := by
    intro hi
    have hi' : LinearIndependent ℚ (fun x : ↥T => V x.val) := hi
    have he := hi'.fintype_card_le_finrank
    rw [Fintype.card_coe, Module.finrank_pi, Fintype.card_fin] at he
    exact hbig.not_ge he
  rw [linearIndepOn_finset_iff] at hdep
  push Not at hdep
  obtain ⟨c,hs,y,hy,hyc⟩ := hdep
  let a (x : ℕ) := if x ∈ T then c x else 0
  have ha : ∀ j : ℕ, j ≤ 3 → (∑ x ∈ S, a x * (x : ℚ)^j) = 0 := by
    intro j hj
    have he := congrFun hs (⟨j,by omega⟩ : Fin 4)
    have hsum := Finset.sum_apply (M := fun _ : Fin 4 => ℚ)
      (⟨j,by omega⟩ : Fin 4) T (fun x => c x • V x)
    have hcoord := hsum.symm.trans he
    simp only [Pi.smul_apply,smul_eq_mul,V,Pi.zero_apply] at hcoord
    calc
      _ = ∑ x ∈ T, a x * (x : ℚ)^j :=
        (sum_subset (show T ⊆ S from filter_subset _ _) fun x _ hx => by simp [a,hx]).symm
      _ = ∑ x ∈ T, c x * (x : ℚ)^j := sum_congr rfl fun x hx => by simp [a,hx]
      _ = 0 := hcoord
  have ha' : a y ≠ 0 := by simpa [a,hy] using hyc
  have hexg : ∃ g : ℕ → ℚ, (∀ x, x ∉ T → g x = 0) ∧ g y ≠ 0 ∧
      (∀ j : ℕ, j ≤ 3 → (∑ x ∈ S, g x * (x : ℚ)^j) = 0) ∧ 0 ≤ ∑ x ∈ L, g x := by
    rcases le_total 0 (∑ x ∈ L, a x) with h|h
    · exact ⟨a,fun x hx => by simp [a,hx],ha',ha,h⟩
    · refine ⟨fun x => -a x, fun x hx => by simp [a,hx], neg_ne_zero.mpr ha',?_,?_⟩
      · intro j hj
        simp only [neg_mul,sum_neg_distrib,ha j hj,neg_zero]
      · rw [sum_neg_distrib]
        exact neg_nonneg.mpr h
  obtain ⟨g,hg,hgy,hgm,hgl⟩ := hexg
  have hg0 : ∑ x ∈ S, g x = 0 := by simpa using hgm 0 (by decide)
  obtain ⟨z,hz,hgz⟩ := exists_pos_of_sum_zero_of_exists_nonzero g hg0
    ⟨y,(mem_filter.mp hy).1,hgy⟩
  let U := S.filter fun x => 0 < g x
  obtain ⟨b,hb,hmin⟩ := exists_min_image U (fun x => v x / g x)
    ⟨z,mem_filter.mpr ⟨hz,hgz⟩⟩
  obtain ⟨hbs,hgb⟩ := mem_filter.mp hb
  have hbt : b ∈ T := by
    by_contra hb'
    exact hgb.ne' (hg b hb')
  let t := v b / g b
  have ht : 0 ≤ t := div_nonneg (hv.1 b hbs).1 hgb.le
  let u := fun x => v x - t * g x
  have hub : u b = 0 := sub_eq_zero.mpr (div_mul_cancel₀ _ hgb.ne').symm
  have hzero : ∀ x ∈ S, v x = 0 → u x = 0 := by
    intro x hx h
    have hnt : x ∉ T := fun hmem => (mem_filter.mp hmem).2.ne' h
    simp [u,h,hg x hnt]
  have hu : ok u := by
    refine ⟨?_,?_,?_⟩
    · intro x hx
      refine ⟨sub_nonneg.mpr ?_, fun h => hzero x hx ((hv.1 x hx).2 h)⟩
      rcases le_or_gt (g x) 0 with h|h
      · exact le_trans (mul_nonpos_of_nonneg_of_nonpos ht h) (hv.1 x hx).1
      · exact (le_div_iff₀ h).mp (hmin x (mem_filter.mpr ⟨hx,h⟩))
    · intro j hj
      calc
        _ = (∑ x ∈ S, v x * (x : ℚ)^j) - t * ∑ x ∈ S, g x * (x : ℚ)^j := by
          rw [mul_sum, ← sum_sub_distrib]
          refine sum_congr rfl fun x _ => ?_
          dsimp only [u]
          ring
        _ = _ := by rw [hgm j hj,mul_zero,sub_zero,hv.2.1 j hj]
    · dsimp only [u]
      rw [sum_sub_distrib, ← mul_sum]
      exact le_trans (sub_le_self _ (mul_nonneg ht hgl)) hv.2.2
  have hlt : (supp u).card < T.card := by
    apply card_lt_card
    constructor
    · intro x hx
      obtain ⟨hx,hux⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨hx,lt_of_le_of_ne (hv.1 x hx).1
        (fun h => hux.ne' (hzero x hx h.symm))⟩
    · exact fun h => (mem_filter.mp (h hbt)).2.ne' hub
  exact hlt.not_ge (hcard.le.trans (Nat.find_min' hex ⟨u,hu,rfl⟩))
