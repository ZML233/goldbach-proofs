import Mathlib
import Conjectures.TwinPrimes.OddtwinLowSquareModel
open Finset TPLowSq
open scoped Classical
noncomputable section
namespace LowFour

def wt (n : ℕ) (m : Multiset ℕ) (x : ↥(marks m)) := (len m x:ℝ)/n
def part (n : ℕ) (m : Multiset ℕ) (S : Finset ↥(marks m)) := ∑ x ∈ S, wt n m x
def half (t : ℝ) := if t ≤ 1/2 then (if t = 1/2 then (1:ℝ)/2 else 1) else 0
def cnt (n j : ℕ) (m : Multiset ℕ) :=
  ∑ S : Finset ↥(marks m),
    let t := ∑ x ∈ S, wt n m x
    if S.card = j ∧ t ≤ 1/2 then (if t = 1/2 then (1:ℝ)/2 else 1) else 0

def prime (m : Multiset ℕ) := if m.card = 1 then (1:ℝ) else 0
def Q (n : ℕ) (m : Multiset ℕ) := (2-(-1:ℝ)^m.card - cnt n 1 m - cnt n 2 m)/3
def four (b : ℝ) (n : ℕ) (m : Multiset ℕ) :=
  if m.card = 4 ∧ ∀ j ∈ m, b*(n:ℝ) ≤ (j:ℝ) then (1:ℝ) else 0
def test (b : ℝ) (n : ℕ) (m : Multiset ℕ) := prime m - Q n m - 2*four b n m

lemma total (m : Multiset ℕ) : Fintype.card ↥(marks m) = m.card := by
  have h := congrArg Multiset.card (stored m)
  rw [Multiset.card_map] at h
  rw [← card_univ]
  exact h

lemma sumwt {n : ℕ} (hn : 0 < n) {m : Multiset ℕ} (hm : m.sum = n) :
    ∑ i, wt n m i = 1 := by
  have h : ∑ i, len m i = n := (congrArg Multiset.sum (stored m)).trans hm
  unfold wt
  rw [← sum_div,← Nat.cast_sum,h,div_self (by positivity)]

lemma lenmem {m : Multiset ℕ} (x : ↥(marks m)) : len m x ∈ m := by
  have h : len m x ∈ (univ : Finset ↥(marks m)).val.map (len m) :=
    Multiset.mem_map_of_mem _ (mem_univ x)
  rwa [stored] at h

lemma cn (n j : ℕ) (m : Multiset ℕ) :
    cnt n j m = ∑ S ∈ (univ : Finset ↥(marks m)).powersetCard j, half (part n m S) := by
  have eq : (univ : Finset ↥(marks m)).powersetCard j =
      univ.filter (fun S : Finset ↥(marks m) => S.card = j) := by
    ext S
    simp
  rw [eq,sum_filter]
  unfold cnt
  apply sum_congr rfl
  intro S _
  by_cases h : S.card = j <;> simp [h,part,half]

lemma cbound (n j : ℕ) (m : Multiset ℕ) : |cnt n j m| ≤ (m.card:ℝ)^j := by
  rw [cn]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _S ∈ (univ : Finset ↥(marks m)).powersetCard j, (1:ℝ) := by
      apply sum_le_sum
      intro S _
      unfold half
      split_ifs <;> norm_num
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,mul_one,card_powersetCard,card_univ,total]
      exact_mod_cast Nat.choose_le_pow m.card j

lemma paired {n : ℕ} (hn : 0 < n) {m : Multiset ℕ} (hm : m.sum = n)
    (j k : ℕ) (hj : m.card = j+k) : cnt n j m + cnt n k m = (m.card.choose j:ℝ) := by
  let U := (univ : Finset ↥(marks m))
  rw [cn,cn]
  have e : (∑ S ∈ U.powersetCard k, half (part n m S)) =
      ∑ S ∈ U.powersetCard j, half (part n m Sᶜ) := by
    refine sum_bij' (fun S _ => Sᶜ) (fun S _ => Sᶜ) ?_ ?_ ?_ ?_ ?_
    · intro S hS
      exact mem_powersetCard.mpr ⟨subset_univ _,by
        rw [card_compl,total,hj,(mem_powersetCard.mp hS).2]; omega⟩
    · intro S hS
      exact mem_powersetCard.mpr ⟨subset_univ _,by
        rw [card_compl,total,hj,(mem_powersetCard.mp hS).2]; omega⟩
    all_goals intros; simp
  rw [e,← sum_add_distrib]
  calc
    _ = ∑ _S ∈ U.powersetCard j, (1:ℝ) := by
      apply sum_congr rfl
      intro S _
      have h : part n m S + part n m Sᶜ = 1 :=
        (sum_add_sum_compl S (wt n m)).trans (sumwt hn hm)
      unfold half
      split_ifs <;> linarith (config := {splitNe := true})
    _ = _ := by unfold U; rw [sum_const,nsmul_eq_mul,mul_one,card_powersetCard,card_univ,total]

lemma exact_parts {b : ℝ} (hb : 238/1000 ≤ b) {n : ℕ} (hn : 0 < n)
    {m : Multiset ℕ} (hm : m.sum = n) (hg : ∀ j ∈ m, b*(n:ℝ) ≤ (j:ℝ)) :
    test b n m = 0 := by
  have hw (x : ↥(marks m)) : 238/1000 ≤ wt n m x :=
    hb.trans ((le_div_iff₀ (by positivity : 0 < (n:ℝ))).mpr (hg _ (lenmem x)))
  have hl (S : Finset ↥(marks m)) : (S.card:ℝ)*(238/1000) ≤ part n m S := by
    simpa [part] using (sum_le_sum (s := S) (fun x _ => hw x))
  have hsum := sumwt hn hm
  have hc : 1 ≤ m.card := by
    by_contra! hz
    have hm0 : m = 0 := Multiset.card_eq_zero.mp (by omega)
    subst m
    simp at hm
    omega
  have hu := hl univ
  rw [card_univ,total,show part n m univ = 1 from hsum] at hu
  have hc' : m.card ≤ 4 := by
    by_contra! hx
    have he : (5:ℝ) ≤ m.card := by exact_mod_cast hx
    linarith
  interval_cases h : m.card
  · have h1 : cnt n 1 m = 0 := by
      rw [cn]
      apply sum_eq_zero
      intro S hs
      have he : S = univ := eq_of_subset_of_card_le (subset_univ _) (by
        rw [card_univ,total,h,(mem_powersetCard.mp hs).2])
      rw [he,show part n m univ = 1 from hsum]
      norm_num [half]
    have h2 : cnt n 2 m = 0 := by
      rw [cn]
      apply sum_eq_zero
      intro S hs
      have he := card_le_univ S
      rw [total,h,(mem_powersetCard.mp hs).2] at he
      omega
    norm_num [test,prime,Q,four,h,h1,h2]
  · have h1 := paired hn hm 1 1 h
    have h2 : cnt n 2 m = 0 := by
      rw [cn]
      apply sum_eq_zero
      intro S hs
      have he : S = univ := eq_of_subset_of_card_le (subset_univ _) (by
        rw [card_univ,total,h,(mem_powersetCard.mp hs).2])
      rw [he,show part n m univ = 1 from hsum]
      norm_num [half]
    norm_num [test,prime,Q,four,h,h2,Nat.choose] at h1 ⊢
    linarith
  · have h1 := paired hn hm 1 2 h
    norm_num [test,prime,Q,four,h,Nat.choose] at h1 ⊢
    linarith
  · have h1 : cnt n 1 m = 4 := by
      rw [cn]
      calc
        _ = ∑ _S ∈ (univ : Finset ↥(marks m)).powersetCard 1, (1:ℝ) := by
          apply sum_congr rfl
          intro S hs
          have h2 : part n m S + part n m Sᶜ = 1 := (sum_add_sum_compl S _).trans hsum
          have h3 := hl Sᶜ
          rw [card_compl,total,h,(mem_powersetCard.mp hs).2] at h3
          norm_num at h3
          have ht : part n m S < 1/2 := by linarith
          rw [half,if_pos ht.le,if_neg ht.ne]
        _ = _ := by rw [sum_const,nsmul_eq_mul,mul_one,card_powersetCard,card_univ,total,h]; norm_num
    have h2 := paired hn hm 2 2 h
    have ef : four b n m = 1 := if_pos ⟨h,hg⟩
    norm_num [test,prime,Q,ef,h,h1,Nat.choose] at h2 ⊢
    linarith

lemma test_bound (b : ℝ) (n : ℕ) (m : Multiset ℕ) :
    |test b n m| ≤ 4*((m.card:ℝ)+1)^2 := by
  have h1 : |prime m| ≤ 1 := by unfold prime; split <;> norm_num
  have h2 : |four b n m| ≤ 1 := by unfold four; split <;> norm_num
  have h3 := abs_le.mp (cbound n 1 m)
  have h4 := abs_le.mp (cbound n 2 m)
  have h5 : |(-1:ℝ)^m.card| ≤ 1 := by simp
  unfold test Q
  rw [abs_le]
  constructor <;> linarith [abs_le.mp h1,abs_le.mp h2,abs_le.mp h5,
    Nat.cast_nonneg (α := ℝ) m.card,sq_nonneg (m.card:ℝ)]
end LowFour
