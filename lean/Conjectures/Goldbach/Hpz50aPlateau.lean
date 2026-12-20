import Mathlib

open Finset

private theorem countFilter {α : Type} (s : Finset α) (p : α → Prop) [DecidablePred p] :
    (s.filter p).card = ∑ x ∈ s, if p x then 1 else 0 := by
  rw [sum_boole, Nat.cast_id]

-- Split off whole periods, keeping the final incomplete period.
private theorem countPeriods (d n : ℕ) (f : ℕ → ℕ) (hf : ∀ i, f (d+i) = f i) :
    ∑ i ∈ range n, f i = n/d * (∑ i ∈ range d, f i) + ∑ i ∈ range (n % d), f i := by
  have aux (m r : ℕ) : ∑ i ∈ range (d*m+r), f i =
      m * (∑ i ∈ range d, f i) + ∑ i ∈ range r, f i := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [show d*(m+1)+r = d+(d*m+r) by ring, sum_range_add]
      simp_rw [hf]
      rw [ih]
      ring
  simpa only [Nat.div_add_mod] using aux (n/d) (n % d)

private theorem countShift (d s a : ℕ) (hs : s < d) :
    (∑ i ∈ range d, if (a+i) % d < s then 1 else 0 : ℕ) = s := by
  induction a with
  | zero =>
    rw [sum_boole, Nat.cast_id]
    suffices (range d).filter (fun i => (0+i) % d < s) = range s by rw [this, card_range]
    ext i
    simp only [mem_filter, mem_range, zero_add]
    constructor
    · rintro ⟨hi,h⟩
      rwa [Nat.mod_eq_of_lt hi] at h
    · intro hi
      exact ⟨hi.trans hs, by rwa [Nat.mod_eq_of_lt (hi.trans hs)]⟩
  | succ a ih =>
    let f := fun i => if (a+i) % d < s then 1 else 0
    have e := sum_range_succ f d
    rw [sum_range_succ'] at e
    have hd : f d = f 0 := by simp [f]
    rw [hd] at e
    simp_rw [Nat.succ_add, ← Nat.add_succ]
    exact (Nat.add_right_cancel e).trans ih

private theorem splitWindows : (by
  classical
  exact
    ∀ d k l a : ℕ, 0 < d →
      let P := Finset.range k ×ˢ Finset.range l
      (P.filter (fun z => (a+z.1) % d = z.2 % d)).card =
        d*(k/d)*(l/d) + (k/d)*(l % d) + (l/d)*(k % d) +
          ((Finset.range (k % d)).filter (fun i => (a+i) % d < l % d)).card) := by
  intro d k l a hd
  dsimp only
  have col (x : ℕ) (hx : x < d) :
      (∑ j ∈ range l, if x = j % d then 1 else 0 : ℕ) = l/d + (if x < l % d then 1 else 0) := by
    have partialCount (m : ℕ) (hm : m ≤ d) :
        (∑ j ∈ range m, if x = j % d then 1 else 0 : ℕ) = if x < m then 1 else 0 := by
      calc
        _ = ∑ j ∈ range m, if x = j then 1 else 0 := by
          refine sum_congr rfl fun j hj => ?_
          rw [Nat.mod_eq_of_lt ((mem_range.mp hj).trans_le hm)]
        _ = _ := by simp
    rw [countPeriods d l _ (by intro i; simp [Nat.add_mod_left]),
      partialCount d le_rfl, partialCount _ (Nat.mod_lt l hd).le, ite_eq_left hx, mul_one]
  rw [countFilter, sum_product]
  simp only [col _ (Nat.mod_lt _ hd), sum_add_distrib, sum_const, card_range, smul_eq_mul]
  rw [countPeriods d k (fun i => if (a+i) % d < l % d then 1 else 0)
      (by intro i; rw [← add_assoc, add_right_comm a d i, Nat.add_mod_right]),
    countShift d _ a (Nat.mod_lt l hd), sum_boole, Nat.cast_id]
  have e := congrArg (fun x => x*(l/d)) (Nat.div_add_mod k d)
  rw [← e]
  ring

private theorem shortBound {d r s : ℕ} (a : ℕ) (hr : r < d) (hs : s < d) :
    ((range r).filter (fun i => (a+i) % d < s)).card ≤ min r s := by
  apply le_min
  · exact (card_filter_le _ _).trans (card_range r).le
  · have e := countShift d s a hs
    rw [sum_boole, Nat.cast_id] at e
    exact (card_le_card (filter_subset_filter _ (range_mono hr.le))).trans e.le

private theorem zeroShift {d r s : ℕ} (hr : r < d) :
    ((range r).filter (fun i => (0+i) % d < s)).card = min r s := by
  suffices (range r).filter (fun i => (0+i) % d < s) = range (min r s) by rw [this, card_range]
  ext i
  simp only [mem_filter, mem_range, zero_add, lt_min_iff]
  by_cases hi : i < r
  · rw [Nat.mod_eq_of_lt (hi.trans hr)]
  · simp [hi]

theorem Conjectures.Goldbach.Hpz50aPlateau : (by
  classical
  exact
    ∀ (T : Finset ℕ) (d w k l b : ℕ → ℕ) (a : ℕ),
      (∀ i ∈ T, 0 < d i ∧ 0 < w i) →
      let C := fun i t : ℕ =>
        ((Finset.range (k i) ×ˢ Finset.range (l i)).filter
          (fun z => (t+z.1) % d i = z.2 % d i)).card
      let M := ∑ i ∈ T, w i * C i 0
      let V := ∑ i ∈ T, w i * C i (a+b i)
      V ≤ M ∧ (V = M ↔ (∀ i ∈ T,
        ((Finset.range (k i % d i)).filter (fun j => (a+b i+j) % d i < l i % d i)).card =
          min (k i % d i) (l i % d i)))) := by
  classical
  intro T d w k l b a h C M V
  have bound (i : ℕ) (hi : i ∈ T) : w i * C i (a+b i) ≤ w i * C i 0 := by
    obtain ⟨hd,_⟩ := h i hi
    apply Nat.mul_le_mul_left
    unfold C
    rw [splitWindows _ _ _ _ hd, splitWindows _ _ _ 0 hd, zeroShift (Nat.mod_lt _ hd)]
    exact Nat.add_le_add_left (shortBound _ (Nat.mod_lt _ hd) (Nat.mod_lt _ hd)) _
  refine ⟨sum_le_sum bound, ?_⟩
  unfold V M
  rw [sum_eq_sum_iff_of_le bound]
  refine forall_congr' fun i => forall_congr' fun hi => ?_
  obtain ⟨hd,hw⟩ := h i hi
  unfold C
  rw [mul_right_inj' (Nat.ne_of_gt hw), splitWindows _ _ _ _ hd,
    splitWindows _ _ _ 0 hd, zeroShift (Nat.mod_lt _ hd), add_right_inj]
