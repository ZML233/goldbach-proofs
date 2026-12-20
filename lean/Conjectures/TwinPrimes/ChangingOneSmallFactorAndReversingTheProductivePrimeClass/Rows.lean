import Mathlib
import Conjectures.TwinPrimes.ChangingOneSmallFactorAndReversingTheProductivePrimeClass.Window

open Filter Finset Topology
noncomputable section
namespace ProductiveT70


lemma single_bound (P : ℕ → Prop) [DecidablePred P] (s : Finset ℕ) (f : ℕ → ℝ)
    {r : ℝ} (hr : 0 ≤ r) (h1 : ∀ p, P p → f p ≤ r)
    (h2 : ∀ p p', P p → P p' → p = p') :
    (∑ p ∈ s, if P p then f p else 0) ≤ r := by
  by_cases h : ∃ i ∈ s, P i
  · obtain ⟨i,hi,hp⟩ := h
    rw [sum_eq_single_of_mem i hi]
    · rw [ite_eq_left hp]
      exact h1 i hp
    · exact fun j _ hj => ite_eq_right (fun hj' => hj (h2 j i hj' hp))
  · refine le_trans (le_of_eq (sum_eq_zero ?_)) hr
    exact fun i hi => ite_eq_right (fun hp => h ⟨i,hi,hp⟩)

lemma left_ub {X a : ℕ} {v : Bool} {x : ℝ} {S : Finset ℕ}
    (hX : 10 ≤ X) (hx : 2 * (X:ℝ) ≤ x) (hlog : Real.log x ≤ 2 * Real.log X)
    (hs : a ∈ S) (ha : 1 ≤ a) (ha' : a % 3 = 1) (hb : score X a v < 0.01)
    (hw : upper X (shift v) S a ≤ x) :
    leftRow x (shift v) (lower X (shift v) S) (upper X (shift v) S) a ≤
      0.02 * ((allQ X).card:ℝ) := by
  have hL := Real.log_nonneg (show (1:ℝ) ≤ X by exact_mod_cast (by omega : 1 ≤ X))
  let K := 2 * Real.log X
  have hk : 0 ≤ K := by unfold K; positivity
  have hsub := (hit_sub X a v).trans (allQ_sub hx (shift v))
  have hid : (∑ q ∈ dom x (shift v), if q ∈ hit X a v then K else 0) =
      ((hit X a v).card:ℝ) * K := by
    have heq : (dom x (shift v)).filter (fun q => q ∈ hit X a v) = hit X a v := by
      ext q
      rw [mem_filter]
      exact ⟨And.right,fun h => ⟨hsub h,h⟩⟩
    rw [← sum_filter,heq,sum_const,nsmul_eq_mul]
  have htop : ((hit X a v).card:ℝ) * K ≤ 0.02 * ((allQ X).card:ℝ) := by
    unfold K
    linarith [bad_score hb]
  rw [leftRow,sum_comm]
  refine le_trans ?_ (hid.le.trans htop)
  apply sum_le_sum
  intro q _
  apply single_bound _ _ (fun p : ℕ => Real.log p * 1) (by split <;> first | exact hk | exact le_rfl)
  · rintro p ⟨hp,hq,hl,hu,he⟩
    rw [ite_eq_left (contributes hX hs ha ha' hp hq hl hu he),mul_one]
    exact (Real.log_le_log (by exact_mod_cast hp.pos) (hu.trans hw)).trans hlog
  · rintro p p' ⟨_,_,_,_,hp⟩ ⟨_,_,_,_,hp'⟩
    omega

lemma row_deficit {X : ℕ} {v : Bool} {x : ℝ} {S J : Finset ℕ}
    (hX : 10 ≤ X) (hx : 2 * (X:ℝ) ≤ x) (hlog : Real.log x ≤ 2 * Real.log X)
    (hr : ∀ a, 1 ≤ rho (shift v) a) (hsub : S ⊆ J)
    (hs : ∀ a ∈ S, 1 ≤ a ∧ a % 3 = 1 ∧ score X a v < 0.01 ∧ 4 * (a:ℝ) * X ≤ x) :
    ((S.card:ℝ) * (allQ X).card) / 2 ≤
      ∑ a ∈ J, (rightRow x (shift v) (lower X (shift v) S) (upper X (shift v) S) a -
        leftRow x (shift v) (lower X (shift v) S) (upper X (shift v) S) a) := by
  rw [mul_div_assoc,← nsmul_eq_mul,← sum_const]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub ?_)
  · apply sum_le_sum
    intro a ha
    obtain ⟨hp,hmod,hscore,hub⟩ := hs a ha
    have hw := (valid_window hX hx hp hub v S).2.2
    have hh := left_ub hX hx hlog ha hp hmod hscore hw
    have hl := right_lb_of_rho (hr a) ha hx
    linarith [Nat.cast_nonneg (α:=ℝ) (allQ X).card]
  · intro a _ ha
    rw [disabled_left ha hX,sub_zero]
    exact right_nonneg_of_rho (hr a) _ _ _

lemma row_valid {X : ℕ} {v : Bool} {x : ℝ} {S : Finset ℕ}
    (hX : 10 ≤ X) (hx : 2 * (X:ℝ) ≤ x)
    (hs : ∀ a ∈ S, 1 ≤ a ∧ a % 3 = 1 ∧ score X a v < 0.01 ∧ 4 * (a:ℝ) * X ≤ x) (a : ℕ) :
    (X:ℝ)/2 ≤ lower X (shift v) S a ∧ lower X (shift v) S a ≤ upper X (shift v) S a ∧
      upper X (shift v) S a ≤ x := by
  by_cases ha : a ∈ S
  · exact valid_window hX hx (hs a ha).1 (hs a ha).2.2.2 v S
  · simp only [lower,upper,ha,ite_false]
    exact ⟨by linarith [Nat.cast_nonneg (α:=ℝ) X],le_rfl,hx⟩

end ProductiveT70
