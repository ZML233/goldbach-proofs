import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Combinatorics.Enumerative.Partition.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Elementary exponential decay and partition-model vanishing helpers for
Conjectures.TwinPrimes.OddtwinFourMarginCell.
-/

namespace OddtwinFourMarginCellProof

open scoped BigOperators Classical
open Finset

noncomputable section

/-! ## Section 1: Elementary Exponential Decay Helpers -/

private lemma pow_div_factorial_le_exp_of_nonneg {x : ℝ} (hx : 0 ≤ x) (k : ℕ) :
    x ^ k / (Nat.factorial k : ℝ) ≤ Real.exp x := by
  have hsum := Real.sum_le_exp_of_nonneg hx (k + 1)
  have hmem : k ∈ Finset.range (k + 1) := Finset.mem_range.mpr (Nat.lt_succ_self k)
  exact (Finset.single_le_sum (f := fun i => x ^ i / (Nat.factorial i : ℝ))
    (fun i _ => by positivity) hmem).trans hsum

lemma pow_eight_div_four_pow_le (m : ℕ) :
    ((m : ℝ) + 1) ^ 8 / (4 : ℝ) ^ m ≤ (4 * (Nat.factorial 9 : ℝ)) / ((m : ℝ) + 1) := by
  have hexp1 : Real.exp 1 ≤ 4 := Real.exp_one_lt_d9.le.trans (by norm_num)
  have hexpm : Real.exp (m : ℝ) ≤ (4 : ℝ) ^ m := by
    rw [show (m : ℝ) = (m : ℕ) * (1 : ℝ) by simp, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos 1).le hexp1 m
  have hexp9 : ((m : ℝ) + 1) ^ 9 / (Nat.factorial 9 : ℝ) ≤ Real.exp ((m : ℝ) + 1) :=
    pow_div_factorial_le_exp_of_nonneg (by positivity) 9
  have hexpm1 : Real.exp ((m : ℝ) + 1) ≤ 4 * (4 : ℝ) ^ m := by
    rw [Real.exp_add]
    exact (mul_le_mul hexpm hexp1 (Real.exp_pos 1).le (by positivity)).trans_eq (mul_comm _ _)
  have h9 : ((m : ℝ) + 1) ^ 9 ≤ 4 * (Nat.factorial 9 : ℝ) * (4 : ℝ) ^ m := by
    have h1 := hexp9.trans hexpm1
    have hfac : (0 : ℝ) < Nat.factorial 9 := by positivity
    rw [div_le_iff₀ hfac] at h1
    linarith
  have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have h4_pos : (0 : ℝ) < (4 : ℝ) ^ m := by positivity
  rw [div_le_div_iff₀ h4_pos hm1_pos]
  calc
    ((m : ℝ) + 1) ^ 8 * ((m : ℝ) + 1) = ((m : ℝ) + 1) ^ 9 := by ring
    _ ≤ 4 * (Nat.factorial 9 : ℝ) * (4 : ℝ) ^ m := h9

lemma poly_mul_q_neg_le_eventually {q : ℝ} (hq : 3 ≤ q) {A c : ℝ}
    (hA : 0 ≤ A) (hc : 0 < c) (P : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → A * ((n : ℝ) + 1) ^ P * q ^ (-(c * (n : ℝ))) ≤ η := by
  have hq_pos : 0 < q := by linarith
  have hexp1 : Real.exp 1 ≤ q := Real.exp_one_lt_d9.le.trans (by linarith)
  let C0 : ℝ := A * Real.exp c * (Nat.factorial (P + 1) : ℝ) / c ^ (P + 1)
  refine ⟨Nat.ceil (C0 / η) + 1, fun n hn => ?_⟩
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hq_ge_exp : Real.exp (c * (n : ℝ)) ≤ q ^ (c * (n : ℝ)) := by
    have h1 : Real.exp (c * (n : ℝ)) = (Real.exp 1) ^ (c * (n : ℝ)) := by
      rw [← Real.exp_mul, one_mul]
    rw [h1]
    exact Real.rpow_le_rpow (Real.exp_pos 1).le hexp1 (by positivity)
  have hqneg : q ^ (-(c * (n : ℝ))) ≤ Real.exp (-(c * (n : ℝ))) := by
    rw [Real.rpow_neg hq_pos.le, Real.exp_neg]
    exact inv_anti₀ (Real.exp_pos _) hq_ge_exp
  have hpow_exp : ((n : ℝ) + 1) ^ P * Real.exp (-(c * (n : ℝ))) ≤
      Real.exp c * (Nat.factorial (P + 1) : ℝ) / (c ^ (P + 1) * ((n : ℝ) + 1)) := by
    have hfact := pow_div_factorial_le_exp_of_nonneg (x := c * ((n : ℝ) + 1)) (by positivity) (P + 1)
    have hfac_pos : (0 : ℝ) < Nat.factorial (P + 1) := by positivity
    rw [div_le_iff₀ hfac_pos] at hfact
    have hprod_le : (c * ((n : ℝ) + 1)) ^ (P + 1) * Real.exp (-(c * ((n : ℝ) + 1))) ≤
        (Nat.factorial (P + 1) : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_right hfact (Real.exp_pos (-(c * ((n : ℝ) + 1)))).le
      have h2 : Real.exp (c * ((n : ℝ) + 1)) * (Nat.factorial (P + 1) : ℝ) *
          Real.exp (-(c * ((n : ℝ) + 1))) = (Nat.factorial (P + 1) : ℝ) := by
        rw [mul_right_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
      linarith
    have hexp_split : Real.exp (-(c * (n : ℝ))) = Real.exp c * Real.exp (-(c * ((n : ℝ) + 1))) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hexp_split, le_div_iff₀ (by positivity : (0 : ℝ) < c ^ (P + 1) * ((n : ℝ) + 1))]
    calc
      ((n : ℝ) + 1) ^ P * (Real.exp c * Real.exp (-(c * ((n : ℝ) + 1)))) *
          (c ^ (P + 1) * ((n : ℝ) + 1))
        = Real.exp c * ((c * ((n : ℝ) + 1)) ^ (P + 1) * Real.exp (-(c * ((n : ℝ) + 1)))) := by
          rw [mul_pow, pow_succ]; ring
      _ ≤ Real.exp c * (Nat.factorial (P + 1) : ℝ) :=
          mul_le_mul_of_nonneg_left hprod_le (Real.exp_pos c).le
  have hC0_div : C0 / ((n : ℝ) + 1) ≤ η := by
    rw [div_le_iff₀ hn1_pos]
    have hceil : C0 / η ≤ (n : ℝ) + 1 := by
      have h1 : C0 / η ≤ (Nat.ceil (C0 / η) : ℝ) := Nat.le_ceil _
      have h2 : (Nat.ceil (C0 / η) : ℝ) ≤ (n : ℝ) + 1 := by
        exact_mod_cast (show Nat.ceil (C0 / η) ≤ n + 1 by omega)
      linarith
    have := (div_le_iff₀ hη).mp hceil
    linarith
  calc
    A * ((n : ℝ) + 1) ^ P * q ^ (-(c * (n : ℝ)))
      ≤ A * (((n : ℝ) + 1) ^ P * Real.exp (-(c * (n : ℝ)))) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hqneg (by positivity)) hA
    _ ≤ A * (Real.exp c * (Nat.factorial (P + 1) : ℝ) / (c ^ (P + 1) * ((n : ℝ) + 1))) :=
        mul_le_mul_of_nonneg_left hpow_exp hA
    _ = C0 / ((n : ℝ) + 1) := by dsimp only [C0]; rw [div_div, ← mul_div_assoc, mul_assoc]
    _ ≤ η := hC0_div

lemma prod_le_prod_nn {α : Type*} {s : Finset α} {f g : α → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (mem_insert_self _ _))
      (ih (fun i hi => hf i (mem_insert_of_mem hi)) (fun i hi => hfg i (mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi => hf i (mem_insert_of_mem hi))
      ((hf a (mem_insert_self _ _)).trans (hfg a (mem_insert_self _ _)))

/-! ## Section 3: Self-Contained Partition-Model Decay -/

def pWeight (m : Multiset ℕ) : ℝ :=
  ∏ j ∈ m.toFinset, ((j : ℝ) ^ (m.count j) * ((m.count j).factorial : ℝ))⁻¹

private lemma pWeight_nonneg (m : Multiset ℕ) : 0 ≤ pWeight m := by
  unfold pWeight; positivity

private lemma pWeight_cons (m : Multiset ℕ) (j : ℕ) (hj : 0 < j) :
    pWeight (j ::ₘ m) * j * ((j ::ₘ m).count j : ℝ) = pWeight m := by
  let w (a : Multiset ℕ) (i : ℕ) := ((i : ℝ) ^ (a.count i) * ((a.count i).factorial : ℝ))⁻¹
  let S := insert j m.toFinset
  have he : pWeight m = ∏ i ∈ S, w m i := by
    apply prod_subset (subset_insert _ _)
    intro i _ hi
    have hn : i ∉ m := fun h => hi (Multiset.mem_toFinset.mpr h)
    simp [Multiset.count_eq_zero.mpr hn]
  have h : j ∈ S := mem_insert_self _ _
  rw [he]
  change (∏ i ∈ (j ::ₘ m).toFinset, w (j ::ₘ m) i) * _ * _ = _
  rw [Multiset.toFinset_cons, prod_eq_prod_sdiff_singleton_mul h, prod_eq_prod_sdiff_singleton_mul h]
  have hh : (∏ i ∈ S \ {j}, w (j ::ₘ m) i) = ∏ i ∈ S \ {j}, w m i := by
    refine prod_congr rfl fun i hi => ?_
    have hij : i ≠ j := by simpa using (mem_sdiff.mp hi).2
    simp [w, hij]
  rw [hh]
  simp only [w, Multiset.count_cons_self, Nat.factorial_succ, Nat.cast_mul,
    Nat.cast_add, Nat.cast_one, pow_succ]
  field_simp

private lemma remove_one (n : ℕ) (F : ℕ → Multiset ℕ → ℝ) :
    (∑ p : Nat.Partition n, pWeight p.parts *
      ∑ j ∈ p.parts.toFinset, (p.parts.count j : ℝ) * (j : ℝ) * F j (p.parts.erase j)) =
    ∑ j ∈ Icc 1 n, ∑ q : Nat.Partition (n - j), pWeight q.parts * F j q.parts := by
  have incl (p : Nat.Partition n) : p.parts.toFinset ⊆ Icc 1 n := by
    intro j hj
    have h := Multiset.mem_toFinset.mp hj
    exact mem_Icc.mpr ⟨p.parts_pos h, p.parts_sum ▸ Multiset.le_sum_of_mem h⟩
  simp_rw [mul_sum]
  have hswap (p : Nat.Partition n) (f : ℕ → ℝ) :
      ∑ j ∈ p.parts.toFinset, f j = ∑ j ∈ Icc 1 n, if j ∈ p.parts then f j else 0 := by
    rw [← sum_filter]
    have he : (Icc 1 n).filter (fun j => j ∈ p.parts) = p.parts.toFinset := by
      ext j
      simp only [mem_filter, Multiset.mem_toFinset]
      exact ⟨And.right, fun h => ⟨incl p (Multiset.mem_toFinset.mpr h), h⟩⟩
    rw [he]
  simp_rw [hswap]
  rw [sum_comm]
  apply sum_congr rfl
  intro j hj
  obtain ⟨hj', hjn⟩ := mem_Icc.mp hj
  rw [← sum_filter]
  let add (q : Nat.Partition (n - j)) : Nat.Partition n :=
    ⟨j ::ₘ q.parts, by
        intro i hi
        rcases Multiset.mem_cons.mp hi with rfl | h
        · exact hj'
        · exact q.parts_pos h,
      by rw [Multiset.sum_cons, q.parts_sum]; omega⟩
  symm
  apply sum_bij (fun q _ => add q)
  · intro q _; exact mem_filter.mpr ⟨mem_univ _, Multiset.mem_cons_self _ _⟩
  · intro p _ q _ h
    apply Nat.Partition.ext
    have he := congrArg (fun x : Nat.Partition n => x.parts.erase j) h
    simpa [add] using he
  · intro p hp
    have hm := (mem_filter.mp hp).2
    have hs : (p.parts.erase j).sum = n - j := by
      have hh := congrArg Multiset.sum (Multiset.cons_erase hm)
      rw [Multiset.sum_cons, p.parts_sum] at hh
      omega
    let q : Nat.Partition (n - j) :=
      ⟨p.parts.erase j, fun h => p.parts_pos (Multiset.mem_of_mem_erase h), hs⟩
    exact ⟨q, mem_univ _, Nat.Partition.ext (Multiset.cons_erase hm)⟩
  · intro q _
    dsimp [add]
    rw [Multiset.erase_cons_head]
    linear_combination -F j q.parts * pWeight_cons q.parts j hj'

private def pSum (n : ℕ) (f : Multiset ℕ → ℝ) : ℝ :=
  ∑ p : Nat.Partition n, pWeight p.parts * f p.parts

private lemma pSum_zero (f : Multiset ℕ → ℝ) : pSum 0 f = f 0 := by
  let q : Nat.Partition 0 := ⟨0, by simp, by simp⟩
  have hu : (univ : Finset (Nat.Partition 0)) = {q} := by
    ext p
    simp only [mem_univ, mem_singleton, true_iff]
    apply Nat.Partition.ext
    change p.parts = 0
    by_contra hn
    obtain ⟨i, hi, _⟩ := p.parts.exists_min_image id hn
    exact (p.parts_pos hi).ne (Multiset.sum_eq_zero_iff.mp p.parts_sum i hi).symm
  unfold pSum
  rw [hu, sum_singleton]
  simp [q, pWeight]

private lemma pSum_rec (n : ℕ) (f : Multiset ℕ → ℝ) :
    (n : ℝ) * pSum n f = ∑ j ∈ Icc 1 n, pSum (n - j) (fun s => f (j ::ₘ s)) := by
  unfold pSum
  rw [← remove_one n (fun j m => f (j ::ₘ m)), mul_sum]
  apply sum_congr rfl
  intro p _
  have hw : ∑ j ∈ p.parts.toFinset, (p.parts.count j : ℝ) * j = n := by
    have he := sum_multiset_map_count p.parts id
    simp only [Multiset.map_id', id_eq, p.parts_sum, smul_eq_mul] at he
    exact_mod_cast he.symm
  conv_lhs => rw [← hw, sum_mul]
  rw [mul_sum]
  apply sum_congr rfl
  intro j hj
  rw [Multiset.cons_erase (Multiset.mem_toFinset.mp hj)]
  ring

def mMark (s : Multiset ℕ) (f : Multiset ℕ → Multiset ℕ → ℝ) : ℝ :=
  (s.powerset.map fun t => f t (s - t)).sum

private lemma splitMark (s : Multiset ℕ) (j : ℕ) (f : Multiset ℕ → Multiset ℕ → ℝ) :
    mMark (j ::ₘ s) f = mMark s (fun a b => f (j ::ₘ a) b) +
                        mMark s (fun a b => f a (j ::ₘ b)) := by
  unfold mMark
  rw [Multiset.powerset_cons, Multiset.map_add, Multiset.sum_add, Multiset.map_map, add_comm]
  congr 2
  · apply Multiset.map_congr rfl; intro t _; simp
  · apply Multiset.map_congr rfl; intro t ht
    rw [Multiset.cons_sub_of_le _ (Multiset.mem_powerset.mp ht)]

lemma as_fin {α : Type*} [DecidableEq α] (d : α → ℕ) (V : Finset α)
    (f : Multiset ℕ → Multiset ℕ → ℝ) :
    (∑ S ∈ V.powerset, f (S.val.map d) ((V \ S).val.map d)) = mMark (V.val.map d) f := by
  induction V using Finset.induction_on generalizing f with
  | empty => simp [mMark]
  | @insert x V hx ih =>
    rw [sum_powerset_insert hx,
      show (insert x V).val = x ::ₘ V.val from Multiset.ndinsert_of_notMem (show x ∉ V.val from hx),
      Multiset.map_cons, splitMark, ← ih, ← ih, add_comm]
    congr 1
    · refine sum_congr rfl fun S hs => ?_
      have h : x ∉ S := fun he => hx (mem_powerset.mp hs he)
      rw [show insert x V \ insert x S = V \ S by ext a; by_cases e : a = x <;> simp [e, hx],
        show (insert x S).val = x ::ₘ S.val from Multiset.ndinsert_of_notMem (show x ∉ S.val from h),
        Multiset.map_cons]
    · refine sum_congr rfl fun S hs => ?_
      have h : x ∉ S := fun he => hx (mem_powerset.mp hs he)
      rw [show insert x V \ S = insert x (V \ S) by ext a; by_cases e : a = x <;> simp [e, h],
        show (insert x (V \ S)).val = x ::ₘ (V \ S).val from
          Multiset.ndinsert_of_notMem (show x ∉ (V \ S).val from (show x ∉ V \ S from by simp [hx])),
        Multiset.map_cons]

private def pConv (n : ℕ) (f : Multiset ℕ → Multiset ℕ → ℝ) : ℝ :=
  ∑ a ∈ range (n + 1), pSum a (fun s => pSum (n - a) (f s))

private lemma pConv_factor (n : ℕ) (f : Multiset ℕ → Multiset ℕ → ℝ) :
    pSum n (fun m => mMark m f) = pConv n f := by
  have swap : ∀ a b (g : Multiset ℕ → Multiset ℕ → ℝ),
      pSum a (fun s => pSum b (g s)) = pSum b (fun s => pSum a (fun t => g t s)) := by
    intro a b g
    simp only [pSum, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  have refl : ∀ m (F : ℕ → ℕ → ℝ),
      (∑ a ∈ range (m + 1), F a (m - a)) = ∑ a ∈ range (m + 1), F (m - a) a := by
    intro m F
    rw [← sum_range_reflect (fun a => F a (m - a))]
    exact sum_congr rfl fun i hi => by
      have := mem_range.mp hi; dsimp; rw [Nat.sub_sub_self (by omega)]
  have leftrec : ∀ m (g : Multiset ℕ → Multiset ℕ → ℝ),
      (∑ a ∈ range (m + 1), (a : ℝ) * pSum a (fun s => pSum (m - a) (g s))) =
        ∑ j ∈ Icc 1 m, pConv (m - j) (fun x y => g (j ::ₘ x) y) := by
    intro m g
    let term (a j : ℕ) := pSum (a - j) (fun x => pSum (m - a) (fun y => g (j ::ₘ x) y))
    calc
      _ = ∑ a ∈ range (m + 1), ∑ j ∈ Icc 1 m, if j ≤ a then term a j else 0 := by
        refine sum_congr rfl fun a ha => ?_
        rw [← sum_filter, show (Icc 1 m).filter (fun j => j ≤ a) = Icc 1 a by
          ext j; have := mem_range.mp ha; simp; omega]
        exact pSum_rec a (fun x => pSum (m - a) (g x))
      _ = _ := by
        rw [sum_comm]
        refine sum_congr rfl fun j hj => ?_
        have h := (mem_Icc.mp hj).2
        rw [← sum_filter, show (range (m + 1)).filter (fun a => j ≤ a) = Ico j (m + 1) by
            ext a; simp [and_comm], sum_Ico_eq_sum_range, show m + 1 - j = m - j + 1 by omega]
        unfold pConv
        refine sum_congr rfl fun i _ => ?_
        dsimp [term]
        rw [Nat.add_sub_cancel_left, Nat.sub_sub]
  have crec : ∀ (m : ℕ) (g : Multiset ℕ → Multiset ℕ → ℝ),
      (m : ℝ) * pConv m g =
        ∑ j ∈ Icc 1 m, (pConv (m - j) (fun x y => g (j ::ₘ x) y) +
          pConv (m - j) (fun x y => g x (j ::ₘ y))) := by
    intro m g
    have r (k j : ℕ) : pConv k (fun x y => g x (j ::ₘ y)) =
        pConv k (fun x y => g y (j ::ₘ x)) := by
      unfold pConv
      rw [refl k (fun a b => pSum a (fun s => pSum b (fun t => g s (j ::ₘ t))))]
      exact sum_congr rfl fun a _ => swap _ _ _
    simp_rw [r]
    rw [sum_add_distrib, ← leftrec m g, ← leftrec m (fun x y => g y x)]
    rw [refl m (fun a b => (a : ℝ) * pSum a (fun s => pSum b (fun t => g t s))), ← sum_add_distrib]
    unfold pConv
    rw [mul_sum]
    refine sum_congr rfl fun a ha => ?_
    rw [swap (m - a) a, Nat.cast_sub (Nat.le_of_lt_succ (mem_range.mp ha))]
    ring
  induction n using Nat.strong_induction_on generalizing f with
  | ind n ih =>
    by_cases hn : n = 0
    · subst n; simp [pConv, pSum_zero, mMark]
    apply mul_left_cancel₀ (show (n : ℝ) ≠ 0 by exact_mod_cast hn)
    rw [pSum_rec, crec]
    refine sum_congr rfl fun j hj => ?_
    have := mem_Icc.mp hj
    rw [← ih (n - j) (by omega), ← ih (n - j) (by omega)]
    simp only [pSum, splitMark, mul_add, sum_add_distrib]

private def pR (y n : ℕ) : ℝ :=
  pSum n (fun m => if ∀ j ∈ m, y < j then 1 else 0)

private def pS (y n : ℕ) : ℝ :=
  pSum n (fun m => if ∀ j ∈ m, y < j then (-1 : ℝ) ^ m.card else 0)

private def pH (y n : ℕ) : ℝ := ∑ j ∈ range (n + 1), pS y j

private lemma pR_nonneg (y n : ℕ) : 0 ≤ pR y n := by
  unfold pR pSum
  exact sum_nonneg fun p _ => mul_nonneg (pWeight_nonneg _) (by dsimp only; split_ifs <;> norm_num)

private lemma pR_zero (y : ℕ) : pR y 0 = 1 := by simp [pR, pSum_zero]

private lemma pR_rec (y n : ℕ) : (n : ℝ) * pR y n = ∑ k ∈ range (n - y), pR y k := by
  unfold pR
  rw [pSum_rec]
  have h (j : ℕ) :
      pSum (n - j) (fun s => if ∀ i ∈ j ::ₘ s, y < i then (1 : ℝ) else 0) =
        if y < j then pSum (n - j) (fun s => if ∀ i ∈ s, y < i then 1 else 0) else 0 := by
    by_cases hj : y < j
    · rw [ite_eq_left hj]
      refine sum_congr rfl fun p _ => ?_
      simp [Multiset.mem_cons, hj]
    · rw [ite_eq_right hj]
      exact sum_eq_zero fun p _ => by
        dsimp only
        rw [ite_eq_right (fun hall => hj (hall j (Multiset.mem_cons_self _ _))), mul_zero]
  simp_rw [h]
  rw [← sum_filter, show (Icc 1 n).filter (fun j => y < j) = Ico (y + 1) (n + 1) by
    ext j; simp; omega, sum_Ico_eq_sum_range, show n + 1 - (y + 1) = n - y by omega]
  rw [← sum_range_reflect (fun k => pSum k (fun s => if ∀ i ∈ s, y < i then 1 else 0)) (n - y)]
  exact sum_congr rfl fun k _ => by rw [show n - (y + 1 + k) = n - y - 1 - k by omega]

private lemma pR_le_inv {y : ℕ} (hy : 0 < y) : ∀ n : ℕ, 0 < n → pR y n ≤ (y : ℝ)⁻¹ := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
    have hy_pos : (0 : ℝ) < y := by exact_mod_cast hy
    apply le_of_mul_le_mul_left _ hn_pos
    rw [pR_rec]
    by_cases hny : n ≤ y
    · rw [Nat.sub_eq_zero_of_le hny, range_zero, sum_empty]
      positivity
    · have h1 : 1 ≤ n - y := by omega
      have hsplit : (∑ k ∈ range (n - y), pR y k) = pR y 0 + ∑ k ∈ Ico 1 (n - y), pR y k := by
        rw [← Nat.Ico_zero_eq_range, ← Finset.sum_eq_sum_Ico_succ_bot h1]
      rw [hsplit, pR_zero]
      have htail : (∑ k ∈ Ico 1 (n - y), pR y k) ≤ ((n - y - 1 : ℕ) : ℝ) * (y : ℝ)⁻¹ := by
        calc
          (∑ k ∈ Ico 1 (n - y), pR y k) ≤ ∑ _k ∈ Ico 1 (n - y), (y : ℝ)⁻¹ :=
            sum_le_sum fun k hk => ih k (by have := mem_Ico.mp hk; omega) (mem_Ico.mp hk).1
          _ = ((n - y - 1 : ℕ) : ℝ) * (y : ℝ)⁻¹ := by
            rw [sum_const, Nat.card_Ico, nsmul_eq_mul]
      have hcast : ((n - y - 1 : ℕ) : ℝ) = (n : ℝ) - (y : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
      have hcalc : 1 + ((n : ℝ) - (y : ℝ) - 1) * (y : ℝ)⁻¹ ≤ (n : ℝ) * (y : ℝ)⁻¹ := by
        have : 1 + ((n : ℝ) - (y : ℝ) - 1) * (y : ℝ)⁻¹ = ((n : ℝ) - 1) * (y : ℝ)⁻¹ := by
          field_simp [hy_pos.ne']; ring
        rw [this]
        exact mul_le_mul_of_nonneg_right (by linarith) (inv_nonneg.mpr hy_pos.le)
      rw [hcast] at htail
      linarith [htail, hcalc]

private lemma pS_rec (y n : ℕ) : (n : ℝ) * pS y n = -(∑ j ∈ range (n - y), pS y j) := by
  unfold pS
  rw [pSum_rec]
  have h (j : ℕ) :
      pSum (n - j) (fun s => if ∀ i ∈ j ::ₘ s, y < i then (-1 : ℝ) ^ (j ::ₘ s).card else 0) =
        if y < j then -(pSum (n - j) (fun s => if ∀ i ∈ s, y < i then (-1 : ℝ) ^ s.card else 0)) else 0 := by
    by_cases hj : y < j
    · rw [ite_eq_left hj]
      unfold pSum
      rw [← sum_neg_distrib]
      refine sum_congr rfl fun p _ => ?_
      have : (∀ i ∈ j ::ₘ p.parts, y < i) ↔ (∀ i ∈ p.parts, y < i) := by
        simp [Multiset.mem_cons, hj]
      by_cases hp : ∀ i ∈ p.parts, y < i
      · dsimp only
        rw [ite_eq_left (this.mpr hp), ite_eq_left hp, Multiset.card_cons, pow_succ]; ring
      · dsimp only
        rw [ite_eq_right (fun hc => hp (this.mp hc)), ite_eq_right hp]; ring
    · rw [ite_eq_right hj]
      exact sum_eq_zero fun p _ => by
        dsimp only
        rw [ite_eq_right (fun hall => hj (hall j (Multiset.mem_cons_self _ _))), mul_zero]
  simp_rw [h]
  rw [← sum_filter, sum_neg_distrib]
  congr 1
  rw [show (Icc 1 n).filter (fun j => y < j) = Ico (y + 1) (n + 1) by
    ext j; simp; omega, sum_Ico_eq_sum_range, show n + 1 - (y + 1) = n - y by omega]
  rw [← sum_range_reflect (fun k => pSum k (fun s => if ∀ i ∈ s, y < i then (-1 : ℝ) ^ s.card else 0)) (n - y)]
  exact sum_congr rfl fun k _ => by rw [show n - (y + 1 + k) = n - y - 1 - k by omega]

private lemma pH_zero (y : ℕ) : pH y 0 = 1 := by simp [pH, pS, pSum_zero]

private lemma pH_rec (y n : ℕ) : (n : ℝ) * pH y n = ∑ j ∈ Ico (n - y) n, pH y j := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e : pH y (n + 1) = pH y n + pS y (n + 1) := by unfold pH; rw [sum_range_succ _ (n + 1)]
    rw [e, mul_add, Nat.cast_succ, add_mul, one_mul, ih, ← Nat.cast_succ, pS_rec]
    by_cases hy : y ≤ n
    · rw [show n + 1 - y = n - y + 1 by omega]
      change _ + _ + -pH y (n - y) = _
      rw [← sum_Ico_succ_top (by omega : n - y ≤ n), sum_eq_sum_Ico_succ_bot (by omega : n - y < n + 1)]
      ring
    · simp [show n + 1 - y = 0 by omega, show n - y = 0 by omega, sum_range_succ]

private lemma pH_bounds (y n : ℕ) : 0 ≤ pH y n ∧ pH y n ≤ 1 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n = 0
    · simp [hn, pH_zero]
    have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
    constructor
    · apply nonneg_of_mul_nonneg_right _ hn'
      rw [pH_rec]
      exact sum_nonneg fun i hi => (ih i (mem_Ico.mp hi).2).1
    · apply le_of_mul_le_mul_left _ hn'
      rw [pH_rec, mul_one]
      calc
        _ ≤ ∑ _i ∈ Ico (n - y) n, (1 : ℝ) := sum_le_sum fun i hi => (ih i (mem_Ico.mp hi).2).2
        _ ≤ n := by rw [sum_const, nsmul_eq_mul, mul_one, Nat.card_Ico]; exact_mod_cast Nat.sub_le n (n - y)

private lemma pH_facbound {y : ℕ} (hy : 0 < y) (k n : ℕ) (hn : k * y ≤ n) :
    pH y n * (k.factorial : ℝ) ≤ 1 := by
  induction k generalizing n with
  | zero => simpa using (pH_bounds y n).2
  | succ k ih =>
    rw [Nat.succ_mul] at hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hh : (n : ℝ) * pH y n * (k.factorial : ℝ) ≤ y := by
      rw [pH_rec, sum_mul]
      calc
        _ ≤ ∑ _i ∈ Ico (n - y) n, (1 : ℝ) := sum_le_sum fun i hi => ih i (by have := (mem_Ico.mp hi).1; omega)
        _ = y := by rw [sum_const, nsmul_eq_mul, mul_one, Nat.card_Ico, show n - (n - y) = y by omega]
    apply le_of_mul_le_mul_left _ hn'
    rw [Nat.factorial_succ, Nat.cast_mul, mul_one]
    calc
      _ = (↑(k + 1) : ℝ) * (n * pH y n * (k.factorial : ℝ)) := by push_cast; ring
      _ ≤ ↑(k + 1) * (y : ℝ) := mul_le_mul_of_nonneg_left hh (by positivity)
      _ ≤ n := by exact_mod_cast (show (k + 1) * y ≤ n by rw [Nat.succ_mul]; exact hn)

private lemma pS_signed_decay {y n k : ℕ} (hy : 0 < y) (hn : (k + 1) * y < n) :
    |(n : ℝ) * pS y n| * (k.factorial : ℝ) ≤ 1 := by
  have f : n - y = n - y - 1 + 1 := by rw [Nat.succ_mul] at hn; omega
  rw [pS_rec, abs_neg, f]
  change |pH y (n - y - 1)| * _ ≤ _
  rw [abs_of_nonneg (pH_bounds _ _).1]
  apply pH_facbound hy
  rw [Nat.succ_mul] at hn
  omega

def mLabels (m : Multiset ℕ) : Finset (ℕ × ℕ) :=
  m.toFinset.biUnion fun d => (Finset.range (m.count d)).image fun i => (d, i)

lemma mLabels_map_fst (m : Multiset ℕ) :
    ((Finset.univ : Finset ↥(mLabels m)).val.map fun x => x.1.1) = m := by
  ext d
  have hmap : ((Finset.univ : Finset ↥(mLabels m)).val.map fun x => x.1.1) =
      (mLabels m).val.map Prod.fst := by
    change ((mLabels m).attach.val.map (Prod.fst ∘ Subtype.val)) = _
    rw [Finset.attach_val, ← Multiset.map_map, Multiset.attach_map_val]
  rw [hmap]
  have hcnt : Multiset.count d ((mLabels m).val.map Prod.fst) =
      ((mLabels m).filter (fun p => p.1 = d)).card := by
    rw [Multiset.count_eq_card_filter_eq, Multiset.filter_map, Multiset.card_map]
    change (Multiset.filter (fun p : ℕ × ℕ => d = p.1) (mLabels m).val).card =
      (Multiset.filter (fun p : ℕ × ℕ => p.1 = d) (mLabels m).val).card
    congr 1
    exact Multiset.filter_congr fun p _ => eq_comm
  rw [hcnt]
  by_cases hd : d ∈ m
  · have hfilt : (mLabels m).filter (fun p => p.1 = d) =
        (Finset.range (m.count d)).image (fun i => (d, i)) := by
      ext ⟨a, b⟩
      simp only [mLabels, mem_filter, mem_biUnion, Multiset.mem_toFinset, mem_image, mem_range]
      constructor
      · rintro ⟨⟨d', _, i, hi, heq⟩, ha⟩
        have hda : d' = d := by cases heq; exact ha
        subst hda
        exact ⟨i, hi, heq⟩
      · rintro ⟨i, hi, heq⟩
        exact ⟨⟨d, hd, i, hi, heq⟩, by cases heq; rfl⟩
    rw [hfilt, Finset.card_image_of_injective _ (fun _ _ h => by cases h; rfl), Finset.card_range]
  · have hfilt : (mLabels m).filter (fun p => p.1 = d) = ∅ := by
      ext ⟨a, b⟩
      simp only [mLabels, mem_filter, mem_biUnion, Multiset.mem_toFinset, mem_image, mem_range,
        notMem_empty, iff_false]
      rintro ⟨⟨d', hd', i, _, heq⟩, ha⟩
      have : d' = d := by cases heq; exact ha
      exact hd (this ▸ hd')
    rw [hfilt, Finset.card_empty, Multiset.count_eq_zero.mpr hd]

def ZcBox (n : ℕ) (a b c : ℝ) (m : Multiset ℕ) : ℝ :=
  ∑ S : Finset ↥(mLabels m),
    let t := ∑ x ∈ S, (x.1.1 : ℝ) / n
    if t ∈ Set.Ico a b then (if t = 1 / 2 then (1 : ℝ) / 2 else 1) * (t - c) * (-1 : ℝ) ^ Sᶜ.card
    else 0

lemma Zc_eq_mMark (n : ℕ) (c a b : ℝ) (hb : b < 1 / 2) (m : Multiset ℕ) :
    ZcBox n a b c m =
    mMark m (fun u v => if ((u.sum : ℝ) / n) ∈ Set.Ico a b then (((u.sum : ℝ) / n) - c) * (-1 : ℝ) ^ v.card else 0) := by
  unfold ZcBox
  let V : Finset ↥(mLabels m) := Finset.univ
  have h1 :
      (∑ S : Finset ↥(mLabels m),
        let t := (∑ x ∈ S, (x.1.1 : ℝ) / n)
        if t ∈ Set.Ico a b then (if t = 1 / 2 then (1 : ℝ) / 2 else 1) * (t - c) * (-1 : ℝ) ^ Sᶜ.card else 0) =
      ∑ S ∈ V.powerset,
        let u := S.val.map (fun x : ↥(mLabels m) => x.1.1)
        let v := (V \ S).val.map (fun x : ↥(mLabels m) => x.1.1)
        if ((u.sum : ℝ) / n) ∈ Set.Ico a b then (((u.sum : ℝ) / n) - c) * (-1 : ℝ) ^ v.card else 0 := by
    rw [Finset.powerset_univ]
    refine Finset.sum_congr rfl fun S _ => ?_
    have ht : (∑ x ∈ S, (x.1.1 : ℝ) / n) = ((S.val.map (fun x : ↥(mLabels m) => x.1.1)).sum : ℝ) / n := by
      rw [← Finset.sum_div]
      congr 1
      change (S.val.map (Nat.cast (R := ℝ) ∘ fun x : ↥(mLabels m) => x.1.1)).sum = _
      rw [← Multiset.map_map, Nat.cast_multiset_sum]
    have hc : Sᶜ.card = ((V \ S).val.map (fun x : ↥(mLabels m) => x.1.1)).card := by
      rw [Multiset.card_map]
      exact congrArg Finset.card (by ext x; simp [V])
    rw [ht, hc]
    dsimp only
    by_cases hmem : ((S.val.map (fun x : ↥(mLabels m) => x.1.1)).sum : ℝ) / n ∈ Set.Ico a b
    · have hne : ((S.val.map (fun x : ↥(mLabels m) => x.1.1)).sum : ℝ) / n ≠ 1 / 2 := (hmem.2.trans hb).ne
      simp only [hmem, ite_true, hne, ite_false, one_mul]
    · simp only [hmem, ite_false]
  rw [h1]
  simpa only [V, mLabels_map_fst] using
    as_fin (fun x : ↥(mLabels m) => x.1.1) V
      (fun u v => if ((u.sum : ℝ) / n) ∈ Set.Ico a b then (((u.sum : ℝ) / n) - c) * (-1 : ℝ) ^ v.card else 0)

lemma model_bound_on_box (A B C₀ : ℝ) (ha : 17/50 ≤ A) (hab : A < B)
    (hb : B ≤ 19/40) (hc0 : 0 ≤ C₀) (hc1 : C₀ ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ k_m : ℝ, 0 < k_m ∧ ∀ κ : ℝ, 0 < κ → κ ≤ k_m →
      ∀ᶠ n : ℕ in Filter.atTop,
        let y := min ⌊κ * n⌋₊ (n - 1)
        |∑ a ∈ (Finset.univ : Finset (Nat.Partition n)).filter (fun a => ∀ j ∈ a.parts, y < j),
          ((n : ℝ) * pWeight a.parts) * ZcBox n A B C₀ a.parts| ≤ ε := by
  let M_fac : ℕ := max 6 (Nat.ceil (48 / ε) + 2)
  let k_m : ℝ := 1 / (4 * (M_fac : ℝ))
  have hk_m_pos : 0 < k_m := by dsimp only [k_m, M_fac]; positivity
  refine ⟨k_m, hk_m_pos, fun κ hκ0 hκle => ?_⟩
  have hκ_small : κ ≤ 1 / 24 := by
    have hM6 : (6 : ℝ) ≤ (M_fac : ℝ) := by exact_mod_cast le_max_left 6 _
    dsimp only [k_m] at hκle
    have : (1 : ℝ) / (4 * (M_fac : ℝ)) ≤ 1 / 24 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
    linarith
  let K : ℕ := ⌊1 / (3 * κ)⌋₊
  have hK_ge_M : M_fac ≤ K := by
    have h1 : (M_fac : ℝ) ≤ 1 / (3 * κ) := by
      have hκM : κ ≤ 1 / (4 * (M_fac : ℝ)) := hκle
      have hMpos : (0 : ℝ) < (M_fac : ℝ) := by positivity
      have hprod : 4 * (M_fac : ℝ) * κ ≤ 1 := by
        have := (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * (M_fac : ℝ))).mp hκM
        linarith
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < 3 * κ)]
      nlinarith
    exact Nat.le_floor h1
  have hK6 : 6 ≤ K := (le_max_left 6 _).trans hK_ge_M
  have hK_fac : (K.factorial : ℝ) ≥ (K : ℝ) * ((K - 1 : ℕ) : ℝ) := by
    have h1 : K * (K - 1) ≤ K.factorial := by
      have hrec : K.factorial = K * (K - 1) * (K - 2).factorial := by
        cases hK : K with
        | zero => omega
        | succ k1 =>
          cases hk1 : k1 with
          | zero => omega
          | succ k2 => simp [Nat.factorial_succ, mul_assoc]
      rw [hrec]
      exact Nat.le_mul_of_pos_right _ (Nat.factorial_pos _)
    exact_mod_cast h1
  have hbound_K : (4 / κ) / (K.factorial : ℝ) ≤ ε := by
    have hinv_le : 1 / κ ≤ 6 * (K : ℝ) := by
      have h1 : 1 / (3 * κ) < (K : ℝ) + 1 := Nat.lt_floor_add_one _
      have h2 : 1 / κ = 3 * (1 / (3 * κ)) := by field_simp [hκ0.ne']
      have h3 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast (show 1 ≤ K by omega)
      linarith
    have hKm1 : 48 / ε ≤ ((K - 1 : ℕ) : ℝ) := by
      have h1 : 48 / ε ≤ (Nat.ceil (48 / ε) : ℝ) := Nat.le_ceil _
      have h2 : Nat.ceil (48 / ε) + 1 ≤ K - 1 := by
        have := (le_max_right 6 (Nat.ceil (48 / ε) + 2)).trans hK_ge_M; omega
      have h3 : (Nat.ceil (48 / ε) : ℝ) ≤ ((K - 1 : ℕ) : ℝ) := by exact_mod_cast (show Nat.ceil (48 / ε) ≤ K - 1 by omega)
      linarith
    have hKpos : (0 : ℝ) < (K : ℝ) := by positivity
    have hKm1pos : (0 : ℝ) < ((K - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < K - 1 by omega)
    calc
      (4 / κ) / (K.factorial : ℝ)
        ≤ (24 * (K : ℝ)) / ((K : ℝ) * ((K - 1 : ℕ) : ℝ)) := by
          refine div_le_div₀ (by positivity) (by rw [show (4 : ℝ) / κ = 4 * (1 / κ) by ring]; linarith) (by positivity) hK_fac
      _ = 24 / ((K - 1 : ℕ) : ℝ) := by field_simp [hKpos.ne']
      _ ≤ 48 / ((K - 1 : ℕ) : ℝ) := div_le_div_of_nonneg_right (by norm_num) hKm1pos.le
      _ ≤ ε := by rwa [div_le_iff₀ hKm1pos, ← div_le_iff₀' hε]
  let N0 : ℕ := max 1000 (Nat.ceil (4 / κ) + 10)
  filter_upwards [Filter.eventually_ge_atTop N0] with n hn
  have hn1000 : 1000 ≤ n := (le_max_left 1000 _).trans hn
  have hn_κ : 4 / κ ≤ (n : ℝ) := by
    have h1 : 4 / κ ≤ (Nat.ceil (4 / κ) : ℝ) := Nat.le_ceil _
    have h2 : Nat.ceil (4 / κ) ≤ n := le_trans (by omega) ((le_max_right 1000 _).trans hn)
    exact h1.trans (by exact_mod_cast h2)
  have hκn4 : 4 ≤ κ * (n : ℝ) := by rwa [div_le_iff₀ hκ0, mul_comm] at hn_κ
  have hy_eq : min ⌊κ * (n : ℝ)⌋₊ (n - 1) = ⌊κ * (n : ℝ)⌋₊ := by
    apply min_eq_left
    have hle : (⌊κ * (n : ℝ)⌋₊ : ℝ) ≤ κ * (n : ℝ) := Nat.floor_le (by positivity)
    have h1 : (⌊κ * (n : ℝ)⌋₊ : ℝ) ≤ (n : ℝ) - 1 := by
      have : (n : ℝ) ≥ 1000 := by exact_mod_cast hn1000
      nlinarith
    exact_mod_cast (show (⌊κ * (n : ℝ)⌋₊ : ℝ) ≤ ((n - 1 : ℕ) : ℝ) by rw [Nat.cast_sub (by omega)]; push_cast; linarith)
  dsimp only
  rw [hy_eq]
  set y : ℕ := ⌊κ * (n : ℝ)⌋₊
  have hy_pos : 0 < y := Nat.floor_pos.mpr (by linarith)
  have hy_le : (y : ℝ) ≤ κ * (n : ℝ) := Nat.floor_le (by positivity)
  have hy_ge : κ * (n : ℝ) / 2 ≤ (y : ℝ) := by
    have := Nat.sub_one_lt_floor (κ * (n : ℝ))
    linarith
  -- Rewrite the filtered partition sum using `Zc_eq_mMark` and `pConv_factor`.
  have hsum_eq :
      (∑ a ∈ (Finset.univ : Finset (Nat.Partition n)).filter (fun a => ∀ j ∈ a.parts, y < j),
          ((n : ℝ) * pWeight a.parts) * ZcBox n A B C₀ a.parts) =
      (n : ℝ) * ∑ d ∈ (Finset.range (n + 1)).filter
          (fun d : ℕ => ((d : ℝ) / n) ∈ Set.Ico A B),
        ((d : ℝ) / n - C₀) * pR y d * pS y (n - d) := by
    rw [Finset.sum_filter]
    let G : Multiset ℕ → Multiset ℕ → ℝ := fun u v =>
      (if ∀ j ∈ u, y < j then (1 : ℝ) else 0) *
      (if ∀ j ∈ v, y < j then (-1 : ℝ) ^ v.card else 0) *
      (if ((u.sum : ℝ) / n) ∈ Set.Ico A B then
        ((u.sum : ℝ) / n - C₀) else 0)
    have h1 :
        (∑ a : Nat.Partition n,
          if ∀ j ∈ a.parts, y < j then
            ((n : ℝ) * pWeight a.parts) * ZcBox n A B C₀ a.parts
          else 0) = (n : ℝ) * pSum n (fun m => mMark m G) := by
      unfold pSum
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Zc_eq_mMark n C₀ A B (by linarith only [hab, hb])]
      by_cases ha : ∀ j ∈ a.parts, y < j
      · rw [ite_eq_left ha, mul_assoc]
        dsimp only
        congr 2
        unfold mMark
        congr 1
        refine Multiset.map_congr rfl fun u hu => ?_
        have hle : u ≤ a.parts := Multiset.mem_powerset.mp hu
        have hu' : ∀ j ∈ u, y < j := fun j hj => ha j (Multiset.mem_of_le hle hj)
        have hv' : ∀ j ∈ a.parts - u, y < j := fun j hj => ha j (Multiset.mem_of_le (Multiset.sub_le_self _ _) hj)
        dsimp only [G]
        rw [ite_eq_left hu', ite_eq_left hv']
        split_ifs <;> ring
      · rw [ite_eq_right ha]
        symm
        dsimp only
        suffices hm0 : mMark a.parts G = 0 by rw [hm0, mul_zero, mul_zero]
        unfold mMark
        apply Multiset.sum_eq_zero
        intro r hr
        obtain ⟨u, hu, rfl⟩ := Multiset.mem_map.mp hr
        have hle : u ≤ a.parts := Multiset.mem_powerset.mp hu
        have hnot : ¬ ((∀ j ∈ u, y < j) ∧ (∀ j ∈ a.parts - u, y < j)) := by
          rintro ⟨h1u, h2v⟩
          apply ha
          intro j hj
          by_cases hju : j ∈ u
          · exact h1u j hju
          · apply h2v j
            rw [← Multiset.count_pos, Multiset.count_sub, Multiset.count_eq_zero.mpr hju, Nat.sub_zero]
            exact Multiset.count_pos.mpr hj
        dsimp only [G]
        by_cases h1u : ∀ j ∈ u, y < j
        · have h2v : ¬ ∀ j ∈ a.parts - u, y < j := fun h => hnot ⟨h1u, h⟩
          rw [ite_eq_right h2v, mul_zero, zero_mul]
        · rw [ite_eq_right h1u, zero_mul, zero_mul]
    rw [h1, pConv_factor, pConv, Finset.sum_filter]
    congr 1
    refine Finset.sum_congr rfl fun d _ => ?_
    by_cases hd : ((d : ℝ) / n) ∈ Set.Ico A B
    · rw [ite_eq_left hd]
      unfold pR pS pSum
      have hterm :
          (∑ p : Nat.Partition d, pWeight p.parts *
            ∑ q : Nat.Partition (n - d), pWeight q.parts * G p.parts q.parts) =
          (∑ p : Nat.Partition d, pWeight p.parts * (if ∀ j ∈ p.parts, y < j then 1 else 0)) *
            ((∑ q : Nat.Partition (n - d), pWeight q.parts * (if ∀ j ∈ q.parts, y < j then (-1 : ℝ) ^ q.parts.card else 0)) *
              ((d : ℝ) / n - C₀)) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [mul_assoc]
        congr 1
        rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun q _ => ?_
        dsimp only [G]
        rw [p.parts_sum, ite_eq_left hd]
        ring
      rw [hterm]; ring
    · rw [ite_eq_right hd]
      unfold pSum
      refine Finset.sum_eq_zero fun p _ => ?_
      dsimp only
      suffices hz : (∑ q : Nat.Partition (n - d), pWeight q.parts * G p.parts q.parts) = 0 by
        rw [hz, mul_zero]
      refine Finset.sum_eq_zero fun q _ => ?_
      dsimp only [G]
      rw [p.parts_sum, ite_eq_right hd, mul_zero, mul_zero]
  rw [hsum_eq, abs_mul, abs_of_nonneg (Nat.cast_nonneg n)]
  let Dbox := (Finset.range (n + 1)).filter
    (fun d : ℕ => ((d : ℝ) / n) ∈ Set.Ico A B)
  have hterm_bd : ∀ d ∈ Dbox,
      |((d : ℝ) / n - C₀) * pR y d * pS y (n - d)| ≤
        (y : ℝ)⁻¹ * (2 / ((n : ℝ) * (K.factorial : ℝ))) := by
    intro d hd
    obtain ⟨hdr, hlo, hhi⟩ := mem_filter.mp hd
    have hdn : d ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hdr)
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hd_pos : 0 < d := by
      have : A * n ≤ d := (le_div_iff₀ hn_pos).mp hlo
      have : (1 : ℝ) ≤ d := by
        linarith only [this, mul_le_mul_of_nonneg_right ha hn_pos.le,
          show (1000 : ℝ) ≤ n by exact_mod_cast hn1000]
      exact_mod_cast (show (0 : ℝ) < d by linarith)
    have hnd_gt : (n : ℝ) / 2 < ((n - d : ℕ) : ℝ) := by
      have : (d : ℝ) < B * n := (div_lt_iff₀ hn_pos).mp hhi
      rw [Nat.cast_sub hdn]
      linarith only [this, mul_le_mul_of_nonneg_right hb hn_pos.le, hn_pos]
    have hKy_lt : (K + 1) * y < n - d := by
      have hK_le : (K : ℝ) ≤ 1 / (3 * κ) := Nat.floor_le (by positivity)
      have hprod : ((K : ℝ) + 1) * (y : ℝ) ≤ (1 / 3 + κ) * (n : ℝ) := by
        have h1 : ((K : ℝ) + 1) * (y : ℝ) ≤ (1 / (3 * κ) + 1) * (κ * (n : ℝ)) :=
          mul_le_mul (by linarith) hy_le (Nat.cast_nonneg y) (by positivity)
        have h2 : (1 / (3 * κ) + 1) * (κ * (n : ℝ)) = (1 / 3 + κ) * (n : ℝ) := by
          field_simp [hκ0.ne']
        linarith
      have : ((K + 1 : ℕ) : ℝ) * (y : ℝ) < ((n - d : ℕ) : ℝ) := by
        push_cast; nlinarith
      exact_mod_cast this
    have hS_bd := pS_signed_decay hy_pos hKy_lt
    have hnd_pos : (0 : ℝ) < ((n - d : ℕ) : ℝ) := by linarith
    have hS_le : |pS y (n - d)| ≤ 2 / ((n : ℝ) * (K.factorial : ℝ)) := by
      rw [abs_mul, abs_of_pos hnd_pos] at hS_bd
      have h1 : |pS y (n - d)| ≤ 1 / (((n - d : ℕ) : ℝ) * (K.factorial : ℝ)) := by
        rw [le_div_iff₀ (by positivity)]
        linarith
      refine h1.trans ?_
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hfac_pos : (0 : ℝ) < K.factorial := by positivity
      have hn2nd : (n : ℝ) ≤ 2 * ((n - d : ℕ) : ℝ) := by linarith only [hnd_gt]
      calc
        (1 : ℝ) * ((n : ℝ) * (K.factorial : ℝ)) = (n : ℝ) * (K.factorial : ℝ) := one_mul _
        _ ≤ (2 * ((n - d : ℕ) : ℝ)) * (K.factorial : ℝ) := mul_le_mul_of_nonneg_right hn2nd hfac_pos.le
        _ = 2 * (((n - d : ℕ) : ℝ) * (K.factorial : ℝ)) := by ring
    have hR_le : |pR y d| ≤ (y : ℝ)⁻¹ := by
      rw [abs_of_nonneg (pR_nonneg y d)]
      exact pR_le_inv hy_pos d hd_pos
    have hcoef_le : |(d : ℝ) / n - C₀| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith only [ha, hb, hc0, hc1, hlo, hhi]
    rw [abs_mul, abs_mul]
    calc
      |(d : ℝ) / n - C₀| * |pR y d| * |pS y (n - d)|
        ≤ 1 * (y : ℝ)⁻¹ * (2 / ((n : ℝ) * (K.factorial : ℝ))) :=
          mul_le_mul (mul_le_mul hcoef_le hR_le (abs_nonneg _) (by norm_num)) hS_le
            (abs_nonneg _) (by positivity)
      _ = (y : ℝ)⁻¹ * (2 / ((n : ℝ) * (K.factorial : ℝ))) := by ring
  have hcard_Dbox : (Dbox.card : ℝ) ≤ (n : ℝ) := by
    have hsub : Dbox ⊆ Finset.Icc 1 n := by
      intro d hd
      obtain ⟨hdr, hlo, _⟩ := mem_filter.mp hd
      have hdn : d ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hdr)
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
      have : A * n ≤ d := (le_div_iff₀ hn_pos).mp hlo
      have : (1 : ℝ) ≤ d := by
        linarith only [this, mul_le_mul_of_nonneg_right ha hn_pos.le,
          show (1000 : ℝ) ≤ n by exact_mod_cast hn1000]
      exact mem_Icc.mpr ⟨by exact_mod_cast this, hdn⟩
    have hle : Dbox.card ≤ n := (Finset.card_le_card hsub).trans_eq (by simp)
    exact_mod_cast hle
  have hy_inv_le : (y : ℝ)⁻¹ ≤ 2 / (κ * (n : ℝ)) := by
    rw [inv_eq_one_div, div_le_div_iff₀ (by exact_mod_cast hy_pos) (by positivity)]
    linarith
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  calc
    (n : ℝ) * |∑ d ∈ Dbox, ((d : ℝ) / n - C₀) * pR y d * pS y (n - d)|
      ≤ (n : ℝ) * ∑ d ∈ Dbox, |((d : ℝ) / n - C₀) * pR y d * pS y (n - d)| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hn_pos.le
    _ ≤ (n : ℝ) * ∑ _d ∈ Dbox, ((y : ℝ)⁻¹ * (2 / ((n : ℝ) * (K.factorial : ℝ)))) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm_bd) hn_pos.le
    _ = (n : ℝ) * ((Dbox.card : ℝ) * ((y : ℝ)⁻¹ * (2 / ((n : ℝ) * (K.factorial : ℝ))))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (n : ℝ) * ((n : ℝ) * ((2 / (κ * (n : ℝ))) * (2 / ((n : ℝ) * (K.factorial : ℝ))))) := by
        refine mul_le_mul_of_nonneg_left ?_ hn_pos.le
        exact mul_le_mul hcard_Dbox
          (mul_le_mul_of_nonneg_right hy_inv_le (by positivity)) (by positivity) hn_pos.le
    _ = (4 / κ) / (K.factorial : ℝ) := by
        have hfac_ne : (K.factorial : ℝ) ≠ 0 := by positivity
        field_simp [hn_pos.ne', hκ0.ne', hfac_ne]
        ring
    _ ≤ ε := hbound_K

end
end OddtwinFourMarginCellProof
