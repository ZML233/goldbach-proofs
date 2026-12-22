import Conjectures.Goldbach.RoughShortSubsetIncidenceAndRankMoments.Marked
open Finset
namespace ShortRank

lemma moment (V : Finset ℕ) (c : ℕ → ℝ) (a w : ℝ) (hw : 1 ≤ w)
    (hc : ∑ p ∈ V, c p ≤ 1) :
    (a - 1 + 1/w) * w^V.card ≤ ∑ S ∈ V.powerset, (a - ∑ p ∈ S, c p) * (w-1)^S.card := by
  have wp : 0 < w := by linarith
  have mass (W : Finset ℕ) : ∑ S ∈ W.powerset, (w-1)^S.card = w^W.card := by
    simpa [prod_const] using (prod_one_add (f:=fun _ => w-1) W).symm
  have f (p : ℕ) (hp : p ∈ V) :
      (∑ S ∈ V.powerset.filter (fun S => p ∈ S), c p * (w-1)^S.card) =
        c p * ((1-1/w) * w^V.card) := by
    have eq : V = insert p (V.erase p) := (insert_erase hp).symm
    rw [sum_filter]
    conv_lhs => rw [eq,sum_powerset_insert (notMem_erase _ _)]
    have miss (S) (h : S ∈ (V.erase p).powerset) : p ∉ S :=
      fun g => (mem_erase.mp (mem_powerset.mp h g)).1 rfl
    rw [sum_eq_zero (fun S h => ite_eq_right (miss S h)),zero_add]
    calc
      _ = c p * (w-1) * ∑ S ∈ (V.erase p).powerset, (w-1)^S.card := by
        rw [mul_sum]
        exact sum_congr rfl fun S h => by
          rw [ite_eq_left (mem_insert_self _ _),card_insert_of_notMem (miss S h),pow_succ];ring
      _ = _ := by
        rw [mass,← card_erase_add_one hp,pow_succ]
        field_simp
  have g : (∑ S ∈ V.powerset, (∑ p ∈ S, c p) * (w-1)^S.card) =
      (∑ p ∈ V, c p) * ((1-1/w)*w^V.card) := by
    simp only [sum_mul]
    rw [transpose_sum V _ (fun _ h => mem_powerset.mp h)]
    exact sum_congr rfl f
  simp only [sub_mul, sum_sub_distrib]
  rw [← mul_sum,mass,g]
  have h : 0 ≤ (1 - 1 / w)*w^V.card :=
    mul_nonneg (sub_nonneg.mpr ((div_le_iff₀ wp).mpr (by simpa))) (pow_nonneg wp.le _)
  linarith only [mul_le_mul_of_nonneg_right hc h]

lemma rank_cost (V : Finset ℕ) (c : ℕ → ℝ) (a : ℝ) (l j : ℕ) (hl : V.card = l)
    (hp : 0 < l) (hc : ∑ p ∈ V, c p ≤ 1) :
    (a*l - j) * (l.choose j : ℝ) ≤
      l * ∑ S ∈ powersetCard j V, (a - ∑ p ∈ S, c p) := by
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,card_powersetCard,hl]
  cases j with
  | zero => simp [powersetCard_zero,mul_comm]
  | succ j =>
    have sub : ∀ S ∈ powersetCard (j+1) V, S ⊆ V := fun _ h => (mem_powersetCard.mp h).1
    have g : (∑ S ∈ powersetCard (j+1) V, ∑ p ∈ S, c p) =
        ((l-1).choose j : ℝ) * ∑ p ∈ V, c p := by
      rw [transpose_sum V _ sub,mul_sum]
      apply sum_congr rfl
      intro p h
      rw [mark h,sum_const,nsmul_eq_mul,card_powersetCard,card_erase_of_mem h,hl]
    rw [g]
    have e : (l : ℝ) * ((l-1).choose j : ℝ) = l.choose (j+1) * ((j+1 : ℕ) : ℝ) := by
      have t := Nat.add_one_mul_choose_eq (l-1) j
      rw [Nat.sub_add_cancel hp] at t
      exact_mod_cast t
    have z := mul_le_mul_of_nonneg_left hc (show 0 ≤ (l:ℝ)*((l-1).choose j : ℝ) by positivity)
    linarith only [z,e]

end ShortRank
