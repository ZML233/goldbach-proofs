import Conjectures.TwinPrimes.OddtwinSmallBandElimination.ClosedSwitchDefs
import Conjectures.TwinPrimes.OddtwinHalfOddPeeling.Model

namespace SmallBandSelected

open Finset
open scoped Classical
noncomputable section

section Uniform

open OddtwinHalfOddPeelingProof

-- The partition recurrence from OddtwinHalfOddPeeling.Model gives a bound
-- independent of the interval and the bounded weight.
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
  let mkPart (q : Nat.Partition (n - j)) : Nat.Partition n :=
    ⟨j ::ₘ q.parts, by
        intro i hi
        rcases Multiset.mem_cons.mp hi with rfl | h
        · exact hj'
        · exact q.parts_pos h,
      by rw [Multiset.sum_cons, q.parts_sum]; omega⟩
  symm
  apply sum_bij (fun q _ => mkPart q)
  · intro q _; exact mem_filter.mpr ⟨mem_univ _, Multiset.mem_cons_self _ _⟩
  · intro p _ q _ h
    apply Nat.Partition.ext
    have he := congrArg (fun x : Nat.Partition n => x.parts.erase j) h
    simpa [mkPart] using he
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
    dsimp [mkPart]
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

private lemma splitMark (s : Multiset ℕ) (j : ℕ) (f : Multiset ℕ → Multiset ℕ → ℝ) :
    mMark (j ::ₘ s) f = mMark s (fun a b => f (j ::ₘ a) b) +
                        mMark s (fun a b => f a (j ::ₘ b)) := by
  unfold mMark
  rw [Multiset.powerset_cons, Multiset.map_add, Multiset.sum_add, Multiset.map_map, add_comm]
  congr 2
  · apply Multiset.map_congr rfl; intro t _; simp
  · apply Multiset.map_congr rfl; intro t ht
    rw [Multiset.cons_sub_of_le _ (Multiset.mem_powerset.mp ht)]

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

set_option maxHeartbeats 1000000 in
private lemma model_bound_uniform {ε : ℝ} (hε : 0 < ε) :
    ∃ k_m : ℝ, 0 < k_m ∧ ∀ κ : ℝ, 0 < κ → κ ≤ k_m →
      ∀ᶠ n : ℕ in Filter.atTop, ∀ (I : Set ℝ) (f : ℝ → ℝ),
        (∀ x ∈ I, 1 / 5 ≤ x ∧ x ≤ 21 / 40) → (∀ x ∈ I, |f x| ≤ 1) →
        let y := min ⌊κ * n⌋₊ (n - 1)
        |∑ a ∈ (Finset.univ : Finset (Nat.Partition n)).filter (fun a => ∀ j ∈ a.parts, y < j),
          ((n : ℝ) * pWeight a.parts) * mark n I f a.parts| ≤ ε := by
  let M_fac : ℕ := max 6 (Nat.ceil (72 / ε) + 2)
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
  have hbound_K : (6 / κ) / (K.factorial : ℝ) ≤ ε := by
    have hinv_le : 1 / κ ≤ 6 * (K : ℝ) := by
      have h1 : 1 / (3 * κ) < (K : ℝ) + 1 := Nat.lt_floor_add_one _
      have h2 : 1 / κ = 3 * (1 / (3 * κ)) := by field_simp [hκ0.ne']
      have h3 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast (show 1 ≤ K by omega)
      linarith
    have hKm1 : 72 / ε ≤ ((K - 1 : ℕ) : ℝ) := by
      have h1 : 72 / ε ≤ (Nat.ceil (72 / ε) : ℝ) := Nat.le_ceil _
      have h2 : Nat.ceil (72 / ε) + 1 ≤ K - 1 := by
        have := (le_max_right 6 (Nat.ceil (72 / ε) + 2)).trans hK_ge_M; omega
      have h3 : (Nat.ceil (72 / ε) : ℝ) ≤ ((K - 1 : ℕ) : ℝ) := by
        exact_mod_cast (show Nat.ceil (72 / ε) ≤ K - 1 by omega)
      linarith
    have hKpos : (0 : ℝ) < (K : ℝ) := by positivity
    have hKm1pos : (0 : ℝ) < ((K - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < K - 1 by omega)
    calc
      (6 / κ) / (K.factorial : ℝ)
        ≤ (36 * (K : ℝ)) / ((K : ℝ) * ((K - 1 : ℕ) : ℝ)) := by
          refine div_le_div₀ (by positivity)
            (by rw [show (6 : ℝ) / κ = 6 * (1 / κ) by ring]; linarith) (by positivity) hK_fac
      _ = 36 / ((K - 1 : ℕ) : ℝ) := by field_simp [hKpos.ne']
      _ ≤ 72 / ((K - 1 : ℕ) : ℝ) := div_le_div_of_nonneg_right (by norm_num) hKm1pos.le
      _ ≤ ε := by rwa [div_le_iff₀ hKm1pos, ← div_le_iff₀' hε]
  let N0 : ℕ := max 1000 (Nat.ceil (4 / κ) + 10)
  filter_upwards [Filter.eventually_ge_atTop N0] with n hn
  intro I f hI hf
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
    exact_mod_cast (show (⌊κ * (n : ℝ)⌋₊ : ℝ) ≤ ((n - 1 : ℕ) : ℝ) by
      rw [Nat.cast_sub (by omega)]; push_cast; linarith)
  dsimp only
  rw [hy_eq]
  set y : ℕ := ⌊κ * (n : ℝ)⌋₊
  have hy_pos : 0 < y := Nat.floor_pos.mpr (by linarith)
  have hy_le : (y : ℝ) ≤ κ * (n : ℝ) := Nat.floor_le (by positivity)
  have hy_ge : κ * (n : ℝ) / 2 ≤ (y : ℝ) := by
    have := Nat.sub_one_lt_floor (κ * (n : ℝ))
    linarith
  have hsum_eq :
      (∑ a ∈ (Finset.univ : Finset (Nat.Partition n)).filter (fun a => ∀ j ∈ a.parts, y < j),
          ((n : ℝ) * pWeight a.parts) * mark n I f a.parts) =
      (n : ℝ) * ∑ d ∈ (Finset.range (n + 1)).filter
          (fun d : ℕ => ((d : ℝ) / n) ∈ I),
        f ((d : ℝ) / n) * pR y d * pS y (n - d) := by
    rw [Finset.sum_filter]
    let G : Multiset ℕ → Multiset ℕ → ℝ := fun u v =>
      (if ∀ j ∈ u, y < j then (1 : ℝ) else 0) *
      (if ∀ j ∈ v, y < j then (-1 : ℝ) ^ v.card else 0) *
      (if ((u.sum : ℝ) / n) ∈ I then
        f ((u.sum : ℝ) / n) else 0)
    have h1 :
        (∑ a : Nat.Partition n,
          if ∀ j ∈ a.parts, y < j then
            ((n : ℝ) * pWeight a.parts) * mark n I f a.parts
          else 0) = (n : ℝ) * pSum n (fun m => mMark m G) := by
      unfold pSum
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [mark_eq_mMark n I f]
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
    by_cases hd : ((d : ℝ) / n) ∈ I
    · rw [ite_eq_left hd]
      unfold pR pS pSum
      have hterm :
          (∑ p : Nat.Partition d, pWeight p.parts *
            ∑ q : Nat.Partition (n - d), pWeight q.parts * G p.parts q.parts) =
          (∑ p : Nat.Partition d, pWeight p.parts * (if ∀ j ∈ p.parts, y < j then 1 else 0)) *
            ((∑ q : Nat.Partition (n - d), pWeight q.parts * (if ∀ j ∈ q.parts, y < j then (-1 : ℝ) ^ q.parts.card else 0)) *
              f ((d : ℝ) / n)) := by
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
  let Dbox := (Finset.range (n + 1)).filter (fun d : ℕ => ((d : ℝ) / n) ∈ I)
  have hterm_bd : ∀ d ∈ Dbox,
      |f ((d : ℝ) / n) * pR y d * pS y (n - d)| ≤
        (y : ℝ)⁻¹ * (3 / ((n : ℝ) * (K.factorial : ℝ))) := by
    intro d hd
    obtain ⟨hdr, hmem⟩ := mem_filter.mp hd
    obtain ⟨hlo, hhi⟩ := hI _ hmem
    have hdn : d ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hdr)
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hd_pos : 0 < d := by
      have : (1 : ℝ) / 5 * n ≤ d := (le_div_iff₀ hn_pos).mp hlo
      have : (1 : ℝ) ≤ d := by
        linarith only [this, show (1000 : ℝ) ≤ n by exact_mod_cast hn1000]
      exact_mod_cast (show (0 : ℝ) < d by linarith)
    have hnd_ge : (19 : ℝ) / 40 * n ≤ ((n - d : ℕ) : ℝ) := by
      have : (d : ℝ) ≤ 21 / 40 * n := (div_le_iff₀ hn_pos).mp hhi
      rw [Nat.cast_sub hdn]
      linarith only [this]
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
    have hS_le : |pS y (n - d)| ≤ 3 / ((n : ℝ) * (K.factorial : ℝ)) := by
      rw [abs_mul, abs_of_pos hnd_pos] at hS_bd
      have h1 : |pS y (n - d)| ≤ 1 / (((n - d : ℕ) : ℝ) * (K.factorial : ℝ)) := by
        rw [le_div_iff₀ (by positivity)]
        linarith
      refine h1.trans ?_
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hfac_pos : (0 : ℝ) < K.factorial := by positivity
      have hn3nd : (n : ℝ) ≤ 3 * ((n - d : ℕ) : ℝ) := by linarith only [hnd_ge, hn_pos]
      calc
        (1 : ℝ) * ((n : ℝ) * (K.factorial : ℝ)) = (n : ℝ) * (K.factorial : ℝ) := one_mul _
        _ ≤ (3 * ((n - d : ℕ) : ℝ)) * (K.factorial : ℝ) := mul_le_mul_of_nonneg_right hn3nd hfac_pos.le
        _ = 3 * (((n - d : ℕ) : ℝ) * (K.factorial : ℝ)) := by ring
    have hR_le : |pR y d| ≤ (y : ℝ)⁻¹ := by
      rw [abs_of_nonneg (pR_nonneg y d)]
      exact pR_le_inv hy_pos d hd_pos
    have hcoef_le : |f ((d : ℝ) / n)| ≤ 1 := hf _ hmem
    rw [abs_mul, abs_mul]
    calc
      |f ((d : ℝ) / n)| * |pR y d| * |pS y (n - d)|
        ≤ 1 * (y : ℝ)⁻¹ * (3 / ((n : ℝ) * (K.factorial : ℝ))) :=
          mul_le_mul (mul_le_mul hcoef_le hR_le (abs_nonneg _) (by norm_num)) hS_le
            (abs_nonneg _) (by positivity)
      _ = (y : ℝ)⁻¹ * (3 / ((n : ℝ) * (K.factorial : ℝ))) := by ring
  have hcard_Dbox : (Dbox.card : ℝ) ≤ (n : ℝ) := by
    have hsub : Dbox ⊆ Finset.Icc 1 n := by
      intro d hd
      obtain ⟨hdr, hmem⟩ := mem_filter.mp hd
      have hlo := (hI _ hmem).1
      have hdn : d ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hdr)
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
      have : (1 : ℝ) / 5 * n ≤ d := (le_div_iff₀ hn_pos).mp hlo
      have : (1 : ℝ) ≤ d := by
        linarith only [this, show (1000 : ℝ) ≤ n by exact_mod_cast hn1000]
      exact mem_Icc.mpr ⟨by exact_mod_cast this, hdn⟩
    have hle : Dbox.card ≤ n := (Finset.card_le_card hsub).trans_eq (by simp)
    exact_mod_cast hle
  have hy_inv_le : (y : ℝ)⁻¹ ≤ 2 / (κ * (n : ℝ)) := by
    rw [inv_eq_one_div, div_le_div_iff₀ (by exact_mod_cast hy_pos) (by positivity)]
    linarith
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  calc
    (n : ℝ) * |∑ d ∈ Dbox, f ((d : ℝ) / n) * pR y d * pS y (n - d)|
      ≤ (n : ℝ) * ∑ d ∈ Dbox, |f ((d : ℝ) / n) * pR y d * pS y (n - d)| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hn_pos.le
    _ ≤ (n : ℝ) * ∑ _d ∈ Dbox, ((y : ℝ)⁻¹ * (3 / ((n : ℝ) * (K.factorial : ℝ)))) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm_bd) hn_pos.le
    _ = (n : ℝ) * ((Dbox.card : ℝ) * ((y : ℝ)⁻¹ * (3 / ((n : ℝ) * (K.factorial : ℝ))))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (n : ℝ) * ((n : ℝ) * ((2 / (κ * (n : ℝ))) * (3 / ((n : ℝ) * (K.factorial : ℝ))))) := by
        refine mul_le_mul_of_nonneg_left ?_ hn_pos.le
        exact mul_le_mul hcard_Dbox
          (mul_le_mul_of_nonneg_right hy_inv_le (by positivity)) (by positivity) hn_pos.le
    _ = (6 / κ) / (K.factorial : ℝ) := by
        have hfac_ne : (K.factorial : ℝ) ≠ 0 := by positivity
        field_simp [hn_pos.ne', hκ0.ne', hfac_ne]
        ring
    _ ≤ ε := hbound_K


end Uniform

open Hat

private lemma sel_eq_raw (φ : ℝ → ℝ) (hp0 : ∀ t, t < 19 / 40 → φ t = 0)
    (b : ℝ) {n : ℕ} (hn : 0 < n) {m : Multiset ℕ} (hm : m.sum = n) :
    sel φ b n m = raw (Set.Icc (1 - b) (21 / 40)) (fun t => φ (1 - t)) n m := by
  unfold sel raw
  refine sum_bij' (fun S _ => Sᶜ) (fun S _ => Sᶜ)
    (fun _ _ => mem_univ _) (fun _ _ => mem_univ _)
    (fun _ _ => compl_compl _) (fun _ _ => compl_compl _) ?_
  intro S _
  have hsum : mass n m S + mass n m Sᶜ = 1 := by
    unfold mass
    rw [sum_add_sum_compl]
    exact OddtwinHalfOddPeelingProof.sum_mLabels_wt hn hm
  have he : 1 - mass n m Sᶜ = mass n m S := by linarith only [hsum]
  simp only [compl_compl, he]
  by_cases hc : mass n m Sᶜ ∈ Set.Icc (1 - b) (21 / 40)
  · have hs : mass n m S ≤ b := by linarith only [hsum, hc.1]
    rw [ite_eq_left hs, ite_eq_left hc, mul_comm]
  · rw [ite_eq_right hc]
    by_cases hs : mass n m S ≤ b
    · have ht : mass n m S < 19 / 40 := by
        by_contra! hl
        exact hc ⟨by linarith only [hsum, hs], by linarith only [hsum, hl]⟩
      rw [ite_eq_left hs, hp0 _ ht, mul_zero]
    · exact ite_eq_right hs

private lemma model_sel_eq_raw (φ : ℝ → ℝ) (hp0 : ∀ t, t < 19 / 40 → φ t = 0)
    (κ b : ℝ) {n : ℕ} (hn : 0 < n) :
    model κ n (sel φ b n) =
      model κ n (raw (Set.Icc (1 - b) (21 / 40)) (fun t => φ (1 - t)) n) := by
  unfold model
  refine sum_congr rfl fun p _ => ?_
  rw [sel_eq_raw φ hp0 b hn p.parts_sum]

private lemma model_restricted_eq (I : Set ℝ) (g : ℝ → ℝ) (κ' κ : ℝ)
    (hκ : κ' ≤ κ) (n : ℕ) :
    model κ' n (restricted I g κ n) = model κ n (raw I g n) := by
  have hy : Hat.y κ' n ≤ Hat.y κ n :=
    min_le_min (Nat.floor_mono (mul_le_mul_of_nonneg_right hκ (Nat.cast_nonneg n))) le_rfl
  unfold model
  rw [sum_filter, sum_filter]
  refine sum_congr rfl fun p _ => ?_
  unfold restricted
  by_cases h : ∀ j ∈ p.parts, Hat.y κ n < j
  · have h' : ∀ j ∈ p.parts, Hat.y κ' n < j := fun j hj => hy.trans_lt (h j hj)
    simp only [ite_eq_left h, ite_eq_left h']
  · simp only [ite_eq_right h, mul_zero, ite_self]

lemma model_small (I : Set ℝ) (g φ : ℝ → ℝ)
    (hI : ∀ t ∈ I, 6 / 25 ≤ t ∧ t ≤ 9 / 20)
    (hg : ∀ t ∈ I, |g t| ≤ 1) (hp : ∀ t, |φ t| ≤ 1)
    (hp0 : ∀ t, t < 19 / 40 → φ t = 0) (ε : ℝ) (hε : 0 < ε) :
    ∃ k : ℝ, 0 < k ∧ ∀ κ : ℝ, 0 < κ → κ ≤ k →
      ∀ᶠ n in Filter.atTop,
        |model κ n (raw I g n)| ≤ ε ∧
        |model κ n (sel φ (1 / 2) n)| ≤ ε ∧
        |model (κ ^ 512) n (sel φ (1 / 2 - κ ^ 256) n)| ≤ ε ∧
        model (κ ^ 512) n (restricted I g κ n) = model κ n (raw I g n) := by
  have hraw : ∀ t ∈ I, 1 / 5 ≤ t ∧ t ≤ 21 / 40 := by
    intro t ht
    obtain ⟨hl, hu⟩ := hI t ht
    exact ⟨by linarith only [hl], by linarith only [hu]⟩
  have hsel (b : ℝ) (hb : b ≤ 1 / 2) :
      ∀ t ∈ Set.Icc (1 - b) (21 / 40), 1 / 5 ≤ t ∧ t ≤ 21 / 40 := by
    intro t ht
    exact ⟨by linarith only [ht.1, hb], ht.2⟩
  obtain ⟨k, hk, hbound⟩ := model_bound_uniform hε
  refine ⟨min k 1, lt_min hk zero_lt_one, fun κ hκ hκk => ?_⟩
  obtain ⟨hk', h1⟩ := le_min_iff.mp hκk
  have hpow : κ ^ 512 ≤ κ := pow_le_of_le_one hκ.le h1 (by decide : (512 : ℕ) ≠ 0)
  filter_upwards [hbound κ hκ hk', hbound (κ ^ 512) (pow_pos hκ _) (hpow.trans hk'),
    Filter.eventually_ge_atTop 1] with n hc hf hn
  refine ⟨hc I g hraw hg, ?_, ?_, model_restricted_eq I g _ _ hpow n⟩
  · rw [model_sel_eq_raw φ hp0 κ _ hn]
    exact hc _ (fun t => φ (1 - t)) (hsel (1 / 2) le_rfl) (fun _ _ => hp _)
  · rw [model_sel_eq_raw φ hp0 (κ ^ 512) _ hn]
    exact hf _ (fun t => φ (1 - t))
      (hsel (1 / 2 - κ ^ 256) (sub_le_self _ (by positivity))) (fun _ _ => hp _)

end
end SmallBandSelected
