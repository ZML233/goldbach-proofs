import Conjectures.TwinPrimes.OddtwinSubcriticalRowCancellation.FarSwap
import Conjectures.TwinPrimes.OddtwinSubcriticalRowCancellation.FarPeel
import Conjectures.Goldbach.DswCubic.Prop26Bridge

namespace SubCompress

open Hat SubRectSelected Finset EightSecondProof
open scoped Classical
noncomputable section

private lemma mass_lower (n : ℕ) (m : Multiset ℕ) (d : ℝ)
    (hmin : ∀ j ∈ m, d ≤ (j : ℝ) / n) (S : Finset ↥(mLabels m)) :
    (S.card : ℝ) * d ≤ mass n m S := by
  calc
    _ = ∑ _x ∈ S, d := by rw [sum_const, nsmul_eq_mul]
    _ ≤ mass n m S := by
      unfold mass
      refine sum_le_sum fun x _ => ?_
      exact hmin x.1.1 (Multiset.count_pos.mp
        ((Nat.zero_le _).trans_lt ((mem_mLabels m x.1).mp x.2)))

private lemma one_of_pos_mass (n : ℕ) (m : Multiset ℕ) (d : ℝ) (hd : 0 < d)
    (hmin : ∀ j ∈ m, d ≤ (j : ℝ) / n) (S : Finset ↥(mLabels m))
    (hpos : 0 < mass n m S) (hlt : mass n m S < 2*d) : S.card = 1 := by
  have hlt' : (S.card : ℝ) < 2 :=
    (mul_lt_mul_iff_left₀ hd).mp ((mass_lower n m d hmin S).trans_lt hlt)
  have htwo : S.card < 2 := by exact_mod_cast hlt'
  have hne : S.card ≠ 0 := by
    intro h
    rw [card_eq_zero.mp h] at hpos
    simp [mass] at hpos
  omega

private lemma short_zero (c : ℝ) (I : Set ℝ) (hi : Inside I)
    (d : ℝ) (hd : 0 < d) (hI : ∀ t ∈ I, t < d)
    (n : ℕ) (m : Multiset ℕ) (hmin : ∀ j ∈ m, d ≤ (j : ℝ) / n) :
    B c I n m = 0 := by
  unfold B raw
  apply sum_eq_zero
  intro S _
  apply ite_eq_right
  intro hs
  have hpos : 0 < mass n m S :=
    lt_of_lt_of_le (by norm_num : (0:ℝ) < 6/25) (hi _ hs).1
  have hlt := hI _ hs
  have hone := one_of_pos_mass n m d hd hmin S hpos (by linarith only [hd, hlt])
  have hbound := mass_lower n m d hmin S
  rw [hone, Nat.cast_one, one_mul] at hbound
  exact (not_lt.mpr hbound) hlt

private def testRect (c : ℝ) (I : Set ℝ) (t : ℝ) := if t ∈ I then w c t else 0

private lemma testRect_bound (c : ℝ) (hc : 0 < c) (I : Set ℝ) (hi : Inside I) (t : ℝ) :
    |testRect c I t| ≤ 1 := by
  unfold testRect
  split
  next ht => exact rect_w_bound c hc I hi _ ht
  next => norm_num

set_option maxHeartbeats 600000 in
private lemma long_eq (c : ℝ) (I : Set ℝ) (hi : Inside I) (d : ℝ) (hd : 0 < d)
    (hd4 : 1/4 < d) (hI : ∀ t ∈ I, 1-2*d < t)
    (n : ℕ) (hn : 0 < n) (m : Multiset ℕ) (hm : m.sum = n)
    (hmin : ∀ j ∈ m, d ≤ (j : ℝ) / n) :
    B c I n m = sel (testRect c I) (19/40) n m := by
  unfold B raw sel
  refine sum_congr rfl fun S _ => ?_
  by_cases hS : mass n m S ∈ I
  · have htotal : mass n m Sᶜ + mass n m S = 1 := by
      unfold mass
      rw [sum_compl_add_sum]
      exact DswCubicOT.RoughDiscrepancy.sum_partWeight hn hm
    obtain ⟨hlo, hhi⟩ := hi _ hS
    have hlow := hI _ hS
    have hmid : mass n m S ≤ 19/40 := by linarith only [hhi]
    have h₁ := one_of_pos_mass n m d hd hmin S
      (by linarith only [hlo]) (by linarith only [hhi, hd4])
    have h₂ := one_of_pos_mass n m d hd hmin Sᶜ
      (by linarith only [htotal, hhi]) (by linarith only [htotal, hlow])
    rw [ite_eq_left hS, ite_eq_left hmid, testRect, ite_eq_left hS, h₁, h₂, mul_comm]
  · simp only [testRect, ite_eq_right hS, mul_zero, ite_self]

private lemma raw_eight (c : ℝ) (hc : 0 < c) (I : Set ℝ) (hi : Inside I)
    (n : ℕ) (m : Multiset ℕ) : |B c I n m| ≤ (8:ℝ)^m.card :=
  (raw_bound I (w c) (rect_w_bound c hc I hi) n m).trans
    (pow_le_pow_left₀ (by norm_num) (by norm_num) _)

lemma far₁ (F : Type) [Field F] [Fintype F] (h2 : (2:F) ≠ 0)
    (c : ℝ) (hc : 0 < c) (I J : Set ℝ) (hi : Inside I) (hj : Inside J)
    (d l e : ℝ) (hd : 0 < d) (hl : 0 ≤ l) (hle : l < e)
    (he : d + 2*e < 1) (h4 : 4*d < 1+l)
    (hI : ∀ t ∈ I, t < d) (hJ : ∀ t ∈ J, l ≤ t ∧ t ≤ e) :
    Vanish (F := F) (pair c I J) := by
  apply pair_of_emp F h2 c hc I J hi hj
  refine peel_rect F h2 c hc J hj d l e hd hl hle he h4 hJ (B c I) ?_ ?_
  · intro n m
    exact (raw_eight c hc I hi n m).trans
      (le_mul_of_one_le_left (by positivity) (by norm_num))
  · intro n _ m _ hmin
    exact short_zero c I hi d hd hI n m hmin

set_option maxHeartbeats 800000 in
lemma far₂ (F : Type) [Field F] [Fintype F] (h2 : (2:F) ≠ 0)
    (c : ℝ) (hc : 0 < c) (I J : Set ℝ) (hi : Inside I) (hj : Inside J)
    (d l e : ℝ) (hd : 0 < d) (hl : 0 ≤ l) (hle : l < e)
    (he : d + 2*e < 1) (h4 : 4*d < 1+l) (hd4 : 1/4 < d)
    (hI : ∀ t ∈ I, 1-2*d < t) (hJ : ∀ t ∈ J, l ≤ t ∧ t ≤ e) :
    Vanish (F := F) (pair c I J) := by
  apply pair_of_emp F h2 c hc I J hi hj
  let ψ := testRect c I
  let f := fun n m => B c I n m - sel ψ (19/40) n m
  have hp : ∀ t, |ψ t| ≤ 1 := testRect_bound c hc I hi
  have hf : ∀ n m, |f n m| ≤ 6*(8:ℝ)^m.card := by
    intro n m
    unfold f
    refine (abs_sub _ _).trans ?_
    have hu := raw_eight c hc I hi n m
    have hv : |sel ψ (19/40) n m| ≤ (8:ℝ)^m.card :=
      (sel_bound ψ hp _ n m).trans (pow_le_pow_left₀ (by norm_num) (by norm_num) _)
    linarith only [hu, hv, abs_nonneg (B c I n m)]
  have hz := peel_rect F h2 c hc J hj d l e hd hl hle he h4 hJ f hf
    (fun n hn m hm hmin => sub_eq_zero.mpr (long_eq c I hi d hd hd4 hI n hn m hm hmin))
  have hv := van_add hz (swap_rect F h2 c hc J hj ψ hp)
  have hadd (κ : ℝ) (n : ℕ) (s : Fˣ) (h : Polynomial F) :
      emp κ n s h (f n) (B c J n) + emp κ n s h (sel ψ (19/40) n) (B c J n) =
        emp κ n s h (B c I n) (B c J n) := by
    unfold emp
    rw [← mul_add, ← sum_add_distrib]
    congr 1
    refine sum_congr rfl fun x _ => ?_
    dsimp only [f]
    rw [ite_add_ite, ← add_mul, sub_add_cancel, zero_add]
  simpa only [hadd] using hv

end
end SubCompress
