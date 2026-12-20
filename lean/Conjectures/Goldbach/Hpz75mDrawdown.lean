import Mathlib
import Conjectures.Goldbach.Hpz75mHistory
import Conjectures.Goldbach.Hpz75mRecords

/- L-goldbach-hpz75m-drawdown. A dyadic block at a fixed shift uses the
   verified history and record identities. The block average is computed
   for a general edge weight, then used for both signs and squares. -/
namespace Hpz75mDrawdown

open Finset

private lemma shift_sum {q : ℕ} (f : ℕ → ℝ) (hf : ∀ x, f (x+q) = f x) (a : ℕ) :
    (∑ s ∈ range q, f (a+s)) = ∑ s ∈ range q, f s := by
  induction a with
  | zero => simp
  | succ a ih =>
    let g := fun s => f (a+s)
    have h := sum_range_succ g q
    rw [sum_range_succ' g q] at h
    have eq : g q = g 0 := by simp [g, hf]
    rw [eq] at h
    rw [← ih]
    simpa only [g, Nat.succ_add, Nat.add_succ] using add_right_cancel h

private lemma same_count {a b q L : ℕ} (hab : a ≤ b) (hq : 0 < q) (hd : q ∣ L)
    (c : ℝ) :
    (∑ s ∈ range L, if (a+s)/q = (b+s)/q then c else 0) =
      (L:ℝ) * (((q - Nat.dist a b : ℕ) : ℝ) / q * c) := by
  let d := b-a
  let g := fun x => if x/q = (d+x)/q then c else 0
  have hg (x : ℕ) : g (x+q) = g x := by
    simp only [g, ← Nat.add_assoc, Nat.add_div_right _ hq, Nat.add_right_cancel_iff]
  have hone : (∑ s ∈ range q, g s) = ((q-d : ℕ) : ℝ)*c := by
    have hf : (range q).filter (fun s => s/q = (d+s)/q) = range (q-d) := by
      ext s
      simp only [mem_filter, mem_range]
      by_cases hs : s < q
      · rw [Nat.div_eq_of_lt hs, eq_comm (a := 0), Nat.div_eq_zero_iff_lt hq]
        omega
      · omega
    unfold g
    rw [← sum_filter, hf, sum_const, card_range, nsmul_eq_mul]
  have hroll (k : ℕ) :
      (∑ s ∈ range (q*k), g (a+s)) = (k:ℝ) * (((q-d : ℕ) : ℝ)*c) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.mul_succ, sum_range_add, ih]
      simp_rw [← Nat.add_assoc a, shift_sum g hg (a+q*k), hone, Nat.cast_succ, add_mul, one_mul]
  obtain ⟨k, rfl⟩ := hd
  have hb (s : ℕ) : b+s = d+(a+s) := by unfold d; omega
  simp_rw [hb, Nat.dist_eq_sub_of_le hab]
  rw [show (∑ s ∈ range (q*k), if (a+s)/q = (d+(a+s))/q then c else 0) =
      (∑ s ∈ range (q*k), g (a+s)) from rfl, hroll, Nat.cast_mul]
  have hq' : (q:ℝ) ≠ 0 := by positivity
  unfold d
  field_simp

private lemma peak {L h : ℕ} (hl : 0 < L) (Q D : ℕ → ℝ) (X M : ℕ → ℕ → ℝ)
    (hQ : ∀ j ≤ h, (∑ s ∈ range L, X s j) = L * Q j)
    (h0 : Q 0 = 0 ∧ D 0 = 0 ∧ ∀ s < L, M s 0 = 0)
    (hm : ∀ j < h, D (j+1) = max (D j) (Q (j+1)) ∧
      ∀ s < L, M s (j+1) = max (M s j) (X s (j+1))) :
    (L:ℝ) * (D h - Q h)^2 ≤ ∑ s ∈ range L, (M s h - X s h)^2 := by
  have hi (j : ℕ) (hj : j ≤ h) : Q j ≤ D j ∧ (L:ℝ) * D j ≤ ∑ s ∈ range L, M s j := by
    induction j with
    | zero =>
      rw [h0.1, h0.2.1, mul_zero, sum_eq_zero (fun s hs => h0.2.2 s (mem_range.mp hs))]
      exact ⟨le_rfl, le_rfl⟩
    | succ j ih =>
      obtain ⟨hd,hx⟩ := hm j hj
      rw [hd]
      refine ⟨le_max_right _ _, ?_⟩
      rw [mul_max_of_nonneg _ _ (Nat.cast_nonneg L)]
      apply max_le
      · refine (ih (by omega)).2.trans (sum_le_sum fun s hs => ?_)
        rw [hx s (mem_range.mp hs)]
        exact le_max_left _ _
      · rw [← hQ (j+1) hj]
        apply sum_le_sum
        intro s hs
        rw [hx s (mem_range.mp hs)]
        exact le_max_right _ _
  obtain ⟨hd, hb⟩ := hi h le_rfl
  have hc : (L:ℝ)*(D h-Q h) ≤ ∑ s ∈ range L, (M s h-X s h) := by
    rw [sum_sub_distrib, hQ h le_rfl, mul_sub]
    exact sub_le_sub hb le_rfl
  have hs := pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg L) (sub_nonneg.mpr hd)) hc 2
  have hsq := sq_sum_le_card_mul_sum_sq (s := range L) (f := fun s => M s h - X s h)
  rw [card_range] at hsq
  apply le_of_mul_le_mul_left _ (by exact_mod_cast hl : (0:ℝ) < L)
  rw [← mul_assoc, ← sq, ← mul_pow]
  exact hs.trans hsq

end Hpz75mDrawdown

open Finset Hpz75mDrawdown

theorem Conjectures.Goldbach.Hpz75mDrawdown : (by
  classical
  exact
    ∀ (n h : ℕ) (a : Fin n × Fin n → ℝ),
      let L : ℕ := 2^h
      let E := (Finset.univ : Finset (Fin n × Fin n)).filter fun p => p.1 < p.2
      let K := fun (j : ℕ) (p : Fin n × Fin n) =>
        ((2^j - Nat.dist p.1.val p.2.val : ℕ) : ℝ) / (2:ℝ)^j
      let A := fun (w : Fin n → Bool) (p : Fin n × Fin n) => if w p.1 = w p.2 then a p else -a p
      let Q := fun j w => ∑ p ∈ E, K j p * A w p
      let X := fun (s j : ℕ) w => ∑ p ∈ E,
        if (p.1.val+s)/2^j = (p.2.val+s)/2^j then A w p else 0
      ∀ (M : ℕ → ℕ → (Fin n → Bool) → ℝ) (D : ℕ → (Fin n → Bool) → ℝ),
      (∀ w, D 0 w = 0 ∧ ∀ s < L, M s 0 w = 0) →
      (∀ j < h, ∀ w, D (j+1) w = max (D j w) (Q (j+1) w) ∧
        ∀ s < L, M s (j+1) w = max (M s j w) (X s (j+1) w)) →
      (∑ w, (D h w-Q h w)^2) +
        (∑ s ∈ Finset.range L, ∑ j ∈ Finset.range h, ∑ w, (M s (j+1) w-M s j w)^2) / (L:ℝ)
        ≤ (2:ℝ)^n * ∑ p ∈ E, K h p * (a p)^2) := by
  classical
  intro n h a L E K A Q X M D hzero hstep
  have hl : 0 < L := by unfold L; positivity
  have hl' : (0:ℝ) < L := by exact_mod_cast hl
  let block := fun (s j : ℕ) (i : Fin n) => (i.val+s)/2^j
  let R := fun (s j : ℕ) (b : Fin n × Fin n → ℝ) =>
    ∑ p ∈ E, if block s j p.1 = block s j p.2 then b p else 0
  have avg (j : ℕ) (hj : j ≤ h) (b : Fin n × Fin n → ℝ) :
      (∑ s ∈ range L, R s j b) = L * ∑ p ∈ E, K j p * b p := by
    unfold R
    rw [sum_comm, mul_sum]
    apply sum_congr rfl
    intro p hp
    have he : p.1.val ≤ p.2.val := Nat.le_of_lt (mem_filter.mp hp).2
    have hd : 2^j ∣ L := pow_dvd_pow 2 hj
    simpa only [K, block, Nat.cast_pow, Nat.cast_ofNat] using
      same_count he (by positivity : 0 < (2:ℕ)^j) hd (b p)
  have zero (s : ℕ) (w : Fin n → Bool) : X s 0 w = 0 := by
    apply sum_eq_zero
    intro p hp
    have hh : p.1.val < p.2.val := (mem_filter.mp hp).2
    simp [hh.ne]
  have hq (j : ℕ) (hj : j ≤ h) (w : Fin n → Bool) :
      (∑ s ∈ range L, X s j w) = L * Q j w := avg j hj (A w)
  have q0 (w : Fin n → Bool) : Q 0 w = 0 := by
    apply (mul_eq_zero.mp _).resolve_left hl'.ne'
    rw [← hq 0 (Nat.zero_le _) w]
    exact sum_eq_zero fun s _ => zero s w
  let B := fun p => (a p)^2
  have per (s : ℕ) (hs : s ∈ range L) :
      (∑ w, (M s h w - X s h w)^2) +
        (∑ j ∈ range h, ∑ w, (M s (j+1) w - M s j w)^2) = (2:ℝ)^n * R s h B := by
    have merge (j : ℕ) (_hj : j < h) (i r : Fin n) (he : block s j i = block s j r) :
        block s (j+1) i = block s (j+1) r := by
      unfold block at *
      rw [pow_succ, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, he]
    have eh := Conjectures.Goldbach.Hpz75mHistory n h (block s) a merge
    let T := fun j => (univ : Finset (Fin n × Fin n)).filter fun p =>
      p.1 < p.2 ∧ block s j p.1 = block s j p.2
    have re (j : ℕ) (b : Fin n × Fin n → ℝ) :
        (∑ p ∈ T j, b p) = R s j b := by
      unfold R E T
      rw [← sum_filter, filter_filter]
    have hx : (fun j (w : Fin n → Bool) => ∑ p ∈ T j, A w p) = X s := by
      funext j w
      exact re j (A w)
    change (∀ j < h, ∀ v : ℕ → ℝ,
      (∑ w ∈ univ.filter (fun w => ∀ k ≤ j, (fun l w => ∑ p ∈ T l, A w p) k w = v k),
        ((fun l w => ∑ p ∈ T l, A w p) (j+1) w - (fun l w => ∑ p ∈ T l, A w p) j w)) = 0) ∧
      (∑ w, ((fun l w => ∑ p ∈ T l, A w p) h w)^2) = (2:ℝ)^n * ∑ p ∈ T h, B p at eh
    rw [hx, re h B] at eh
    have hs' := mem_range.mp hs
    have hr := Conjectures.Goldbach.Hpz75mRecords (Fin n → Bool) h (X s) (M s)
      (fun w => ⟨zero s w, (hzero w).2 s hs'⟩)
      (fun j hj w => (hstep j hj w).2 s hs') eh.1
    exact hr.symm.trans eh.2
  have hpeak (w : Fin n → Bool) :
      (L:ℝ) * (D h w-Q h w)^2 ≤ ∑ s ∈ range L, (M s h w-X s h w)^2 :=
    peak (h := h) hl (fun j => Q j w) (fun j => D j w) (fun s j => X s j w)
      (fun s j => M s j w) (fun j hj => hq j hj w)
      ⟨q0 w, hzero w⟩ (fun j hj => hstep j hj w)
  apply le_of_mul_le_mul_left _ hl'
  rw [mul_add, mul_div_cancel₀ _ hl'.ne', mul_sum]
  refine (add_le_add (sum_le_sum (fun w _ => hpeak w)) le_rfl).trans ?_
  rw [sum_comm, ← sum_add_distrib, sum_congr rfl per, ← mul_sum, avg h le_rfl]
  unfold B
  exact le_of_eq (by ring)
