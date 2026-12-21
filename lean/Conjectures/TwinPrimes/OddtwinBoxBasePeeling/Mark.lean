import Conjectures.TwinPrimes.OddtwinLowSquareRemainder
import Conjectures.TwinPrimes.OddtwinBoxBasePeeling.Bound
open Finset TPLowSq RemainderLift OddCarrier OddGoldbach DswCartierPellet DswLeastPrime Polynomial
open scoped Classical
noncomputable section
namespace PeelingBase
variable {baseChar : ℕ} [ctx : OddCarrier.Data baseChar]
def wt (n : ℕ) (m : Multiset ℕ) (x : ↥(marks m)) : ℝ := (x.1.1:ℝ)/n
def mass (n : ℕ) (m : Multiset ℕ) (S : Finset ↥(marks m)) := ∑ x ∈ S, wt n m x
def T (l e dY : ℝ) (n : ℕ) (m : Multiset ℕ) :=
  ∑ U : Finset ↥(marks m), if (∀ x ∈ U, dY < wt n m x) ∧ mass n m U ∈ Set.Ico l e
    then (mass n m U - 425/1000) * (-1:ℝ)^Uᶜ.card else 0
def R (l e dY : ℝ) (n : ℕ) (m : Multiset ℕ) :=
  if (∀ j ∈ m, dY < (j:ℝ)/n) ∧ (m.sum:ℝ)/n ∈ Set.Ico l e
  then (m.sum:ℝ)/n - 425/1000 else 0
def rawB (a b : ℝ) (n : ℕ) (m : Multiset ℕ) :=
  ∑ U : Finset ↥(marks m), if mass n m U ∈ Set.Ico a b
    then (mass n m U - 425/1000) * (-1:ℝ)^U.card else 0
def Xb (a b : ℝ) (n : ℕ) (m : Multiset ℕ) :=
  ∑ U : Finset ↥(marks m), if mass n m U ∈ Set.Ico a b then
    (if mass n m U = 1/2 then (1:ℝ)/2 else 1) * (mass n m U - 425/1000) * (-1:ℝ)^Uᶜ.card else 0
lemma cardMarks (m : Multiset ℕ) : (marks m).card = m.card := by
  have h := congrArg Multiset.card (stored m)
  simpa only [Multiset.card_map,Finset.card_val,card_univ,Fintype.card_coe] using h

lemma R_le {l e : ℝ} (hl : 0 < l) (he : e < 1/2) (dY : ℝ) (n : ℕ) (m : Multiset ℕ) :
    |R l e dY n m| ≤ 1 := by
  unfold R
  split
  next h => rw [abs_le]; constructor <;> linarith [h.2.1,h.2.2]
  · norm_num

lemma T_le {l e : ℝ} (hl : 0 < l) (he : e < 1/2) (dY : ℝ) (n : ℕ) (m : Multiset ℕ) :
    |T l e dY n m| ≤ (2:ℝ)^m.card := by
  unfold T
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans (b := ∑ _ : Finset ↥(marks m), (1:ℝ)) ?_ ?_
  · refine sum_le_sum fun S _ => ?_
    split
    next h =>
      rw [abs_mul,abs_pow,abs_neg,abs_one,one_pow,mul_one,abs_le]
      constructor <;> linarith [h.2.1,h.2.2]
    · norm_num
  · simp [Fintype.card_finset,cardMarks]

lemma T_eq (l e dY : ℝ) (n : ℕ) (m : Multiset ℕ) :
    T l e dY n m = (-1:ℝ)^m.card * tr (R l e dY n) m := by
  let U := (univ : Finset ↥(marks m))
  have ht := tr_alt (len m) U (R l e dY n)
  have hs : U.val.map (len m) = m := stored m
  have hc := congrArg Multiset.card hs
  rw [Multiset.card_map] at hc
  change U.card = m.card at hc
  rw [hs] at ht
  rw [ht,← hc,← mul_assoc,← mul_pow]
  rw [show (-1:ℝ)*(-1) = 1 by norm_num, one_pow,one_mul]
  have hu : U.powerset = univ := by ext T; simp only [U,mem_powerset,subset_univ,mem_univ]
  rw [hu]
  unfold T
  apply sum_congr rfl
  intro T _
  have he : Tᶜ.card = U.card - T.card := by
    rw [Finset.compl_eq_univ_sdiff,card_sdiff_of_subset (subset_univ T)]
  let S := T.val.map (len m)
  have hw : (∑ x ∈ T, wt n m x) = (S.sum:ℝ) / n := by
    unfold wt
    rw [← sum_div, ← Nat.cast_sum]
    all_goals rfl
  have heq : (∀ x ∈ T, dY < wt n m x) ↔ (∀ j ∈ S, dY < (j:ℝ)/n) := by
    constructor
    · intro h j hj
      obtain ⟨x,hx,rfl⟩ := Multiset.mem_map.mp hj
      exact h x hx
    · intro h x hx
      exact h (len m x) (Multiset.mem_map.mpr ⟨x,hx,rfl⟩)
  unfold mass R
  rw [hw,he]
  by_cases h : (∀ x ∈ T, dY < wt n m x) ∧ (S.sum:ℝ)/n ∈ Set.Ico l e
  · rw [if_pos h,if_pos (And.intro (heq.mp h.1) h.2),mul_comm]
  · rw [if_neg h,if_neg (fun h' => h ⟨heq.mpr h'.1,h'.2⟩),mul_zero]

lemma mark_sum {l e : ℝ} {y n : ℕ} {h G : Poly} (hn : 0 < n) (he : e < 1/2)
    (hG : G ∈ monics n) (hsq : Squarefree G) (hrough : OddGoldbach.rough y G)
    (hcop : IsCoprime G h) (dY : ℝ) :
    T l e dY n (degType G) =
      ∑ u' ∈ degRange l e n, ∑ D ∈ (OddGoldbach.Critical.Slice.marks y u' h).filter (· ∣ G),
        Weighted.muw (fun P => R l e dY n (degType P)) D (G /ₘ D) := by
  rw [T_eq]
  apply liftMark hn he hG hsq hrough hcop
  intro m hm
  unfold R at hm
  split at hm
  next h => exact ⟨h.2.1,h.2.2.le⟩
  · contradiction

lemma rawB_le {a b : ℝ} (ha : 0 < a) (hb : b < 1/2) (n : ℕ) (m : Multiset ℕ) :
    |rawB a b n m| ≤ (2:ℝ)^m.card := by
  unfold rawB
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans (b := ∑ _ : Finset ↥(marks m), (1:ℝ)) ?_ ?_
  · refine sum_le_sum fun S _ => ?_
    split
    next h =>
      try rw [if_neg (ne_of_lt (h.2.trans hb)),one_mul]
      rw [abs_mul,abs_pow,abs_neg,abs_one,one_pow,mul_one,abs_le]
      constructor <;> linarith [h.1,h.2]
    · norm_num
  · simp [Fintype.card_finset,cardMarks]
lemma Xb_le {a b : ℝ} (ha : 0 < a) (hb : b < 1/2) (n : ℕ) (m : Multiset ℕ) :
    |Xb a b n m| ≤ (2:ℝ)^m.card := by
  unfold Xb
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans (b := ∑ _ : Finset ↥(marks m), (1:ℝ)) ?_ ?_
  · refine sum_le_sum fun S _ => ?_
    split
    next h =>
      try rw [if_neg (ne_of_lt (h.2.trans hb)),one_mul]
      rw [abs_mul,abs_pow,abs_neg,abs_one,one_pow,mul_one,abs_le]
      constructor <;> linarith [h.1,h.2]
    · norm_num
  · simp [Fintype.card_finset,cardMarks]
end PeelingBase
end
