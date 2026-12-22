import Conjectures.TriangleLogSaving.Je05.KA

namespace Je05
open Finset

theorem chkCells_ok : chkCells = true := by decide +kernel
theorem chkPt_ok : chkPt = true := by decide +kernel

lemma mem_cellT {i y : ℕ} : y ∈ cellT i ↔ y ∈ cl i := List.mem_toFinset

lemma pt_facts {y : ℕ} (hy : y < 171) :
    pt y 0 < 57 ∧ 57 ≤ pt y 1 ∧ pt y 1 < 115 ∧ 115 ≤ pt y 2 ∧ pt y 2 < 173 ∧
    ∀ i < 173, (y ∈ cellT i ↔ i = pt y 0 ∨ i = pt y 1 ∨ i = pt y 2) := by
  have h := chkPt_ok
  unfold chkPt at h
  rw [List.all_eq_true] at h
  have h1 := h y (List.mem_range.2 hy)
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h1
  obtain ⟨⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩, f⟩ := h1
  refine ⟨a, b, c, d, e, fun i hi => ?_⟩
  have := f i hi
  rw [mem_cellT, ← List.contains_iff_mem]
  rw [beq_iff_eq] at this
  rw [this]
  simp only [Bool.or_eq_true, beq_iff_eq, or_assoc]

lemma cells_facts {i : ℕ} (hi : i < 173) :
    (∀ x ∈ cellT i, x < 171) ∧
    ∀ x < 171, (x ∈ cellT i ↔ ∃ j < 3, byte i j = x+1) := by
  have h := chkCells_ok
  unfold chkCells at h
  rw [List.all_eq_true] at h
  have h1 := h i (List.mem_range.2 hi)
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, List.mem_range] at h1
  refine ⟨fun x hx => h1.1 x (mem_cellT.1 hx), fun x hx => ?_⟩
  have := h1.2 x hx
  rw [beq_iff_eq] at this
  rw [mem_cellT, ← List.contains_iff_mem, this]
  simp only [List.any_eq_true, List.mem_range, beq_iff_eq]

lemma cellT_sub {i : ℕ} (hi : i < 173) : cellT i ⊆ range 171 :=
  fun x hx => mem_range.2 ((cells_facts hi).1 x hx)

lemma prt_pt {y : ℕ} (hy : y < 171) : prt (pt y 0) = 0 ∧ prt (pt y 1) = 1 ∧ prt (pt y 2) = 2 := by
  obtain ⟨a, b, c, d, e, -⟩ := pt_facts hy
  unfold prt
  refine ⟨by simp [a], by simp [c, show ¬ pt y 1 < 57 by omega], ?_⟩
  simp [show ¬ pt y 2 < 57 by omega, show ¬ pt y 2 < 115 by omega]

lemma prt_lt (i : ℕ) : prt i < 3 := by unfold prt; split_ifs <;> omega

/-- the cell of partition `prt i` containing `y` is `i` -/
lemma pt_eq_of_mem {i y : ℕ} (hi : i < 173) (hy : y ∈ cellT i) : pt y (prt i) = i := by
  have hy' : y < 171 := mem_range.1 (cellT_sub hi hy)
  obtain ⟨a, b, c, d, e, f⟩ := pt_facts hy'
  rcases (f i hi).1 hy with h | h | h
  · rw [h, (prt_pt hy').1]
  · rw [h, (prt_pt hy').2.1]
  · rw [h, (prt_pt hy').2.2]

lemma disjoint_same {i i' : ℕ} (hi : i < 173) (hi' : i' < 173) (hne : i ≠ i')
    (hp : prt i = prt i') : Disjoint (cellT i) (cellT i') := by
  rw [Finset.disjoint_left]
  intro y h1 h2
  have e1 := pt_eq_of_mem hi h1
  have e2 := pt_eq_of_mem hi' h2
  rw [hp] at e1
  exact hne (e1.symm.trans e2)

lemma sum_three (g : ℕ → ℝ) {a b c : ℕ} (ha : a < 57) (hb1 : 57 ≤ b) (hb2 : b < 115)
    (hc1 : 115 ≤ c) (hc2 : c < 173) :
    ∑ i ∈ range 173, (if i = a ∨ i = b ∨ i = c then g i else 0) = g a + g b + g c := by
  rw [← Finset.sum_filter]
  have : (range 173).filter (fun i => i = a ∨ i = b ∨ i = c) = {a, b, c} := by
    ext i
    simp only [mem_filter, mem_range, mem_insert, mem_singleton]
    constructor
    · exact fun h => h.2
    · rintro (h | h | h) <;> subst h <;> omega
  rw [this, sum_insert (by simp; omega), sum_insert (by simp; omega), sum_singleton, add_assoc]

lemma sum_cells (f g : ℕ → ℝ) :
    ∑ i ∈ range 173, g i * ∑ y ∈ cellT i, f y =
      ∑ y ∈ range 171, f y * (g (pt y 0) + g (pt y 1) + g (pt y 2)) := by
  have h1 : ∀ i ∈ range 173, g i * ∑ y ∈ cellT i, f y =
      ∑ y ∈ range 171, if y ∈ cellT i then g i * f y else 0 := by
    intro i hi
    rw [Finset.mul_sum, ← Finset.sum_filter]
    congr 1
    ext y
    simp only [mem_filter, mem_range]
    constructor
    · exact fun h => ⟨(cells_facts (mem_range.1 hi)).1 y h, h⟩
    · exact fun h => h.2
  rw [sum_congr rfl h1, Finset.sum_comm]
  refine sum_congr rfl fun y hy => ?_
  have hy' := mem_range.1 hy
  obtain ⟨a, b, c, d, e, f'⟩ := pt_facts hy'
  have h2 : ∀ i ∈ range 173, (if y ∈ cellT i then g i * f y else 0) =
      if i = pt y 0 ∨ i = pt y 1 ∨ i = pt y 2 then g i * f y else 0 := by
    intro i hi
    exact if_congr (f' i (mem_range.1 hi)) rfl rfl
  rw [sum_congr rfl h2, sum_three (fun i => g i * f y) a b c d e]
  ring

lemma solve (d : ℕ → ℝ) {x : ℕ} (hx : x < 171) :
    (Delta : ℝ) * d x = ∑ i ∈ range 173, (K x i : ℝ) * ∑ y ∈ cellT i, d y := by
  rw [sum_cells d (fun i => (K x i : ℝ))]
  have hKA : ∀ y < 171, K x (pt y 0) + K x (pt y 1) + K x (pt y 2) = if x = y then Delta else 0 := by
    intro y hy
    have h : chkKA (if x < 43 then 0 else if x < 86 then 43 else if x < 129 then 86 else 129)
        (if x < 43 then 43 else if x < 86 then 43 else if x < 129 then 43 else 42) = true := by
      split_ifs
      · exact chkKA0
      · exact chkKA1
      · exact chkKA2
      · exact chkKA3
    unfold chkKA at h
    rw [List.all_eq_true] at h
    have h' := h x (by rw [List.mem_range'_1]; split_ifs <;> omega)
    rw [List.all_eq_true] at h'
    have h'' := h' y (List.mem_range.2 hy)
    exact beq_iff_eq.1 h''
  have : ∀ y ∈ range 171, d y * ((K x (pt y 0) : ℝ) + (K x (pt y 1) : ℝ) + (K x (pt y 2) : ℝ)) =
      if y = x then (Delta : ℝ) * d x else 0 := by
    intro y hy
    have h := hKA y (mem_range.1 hy)
    have h' : ((K x (pt y 0) : ℝ) + (K x (pt y 1) : ℝ) + (K x (pt y 2) : ℝ)) =
        ((if x = y then Delta else 0 : ℤ) : ℝ) := by
      rw [← h]; push_cast; ring
    rw [h']
    by_cases hxy : x = y
    · subst hxy; simp; ring
    · simp [hxy, Ne.symm hxy]
  rw [sum_congr rfl this, sum_ite_eq' (range 171) x, ite_eq_left (mem_range.2 hx)]

lemma part_sum (d : ℕ → ℝ) {p : ℕ} (hp : p < 3) :
    ∑ i ∈ (range 173).filter (fun i => prt i = p), ∑ y ∈ cellT i, d y = ∑ y ∈ range 171, d y := by
  rw [Finset.sum_filter]
  have := sum_cells d (fun i => if prt i = p then 1 else 0)
  simp only [ite_mul, one_mul, zero_mul] at this
  rw [this]
  refine sum_congr rfl fun y hy => ?_
  obtain ⟨h0, h1, h2⟩ := prt_pt (mem_range.1 hy)
  rw [h0, h1, h2]
  interval_cases p <;> simp

lemma part_sum_Ico (d : ℕ → ℝ) {a b p : ℕ} (hab : (a = 0 ∧ b = 57 ∧ p = 0) ∨ (a = 57 ∧ b = 115 ∧ p = 1) ∨
    (a = 115 ∧ b = 173 ∧ p = 2)) :
    ∑ i ∈ Ico a b, ∑ y ∈ cellT i, d y = ∑ y ∈ range 171, d y := by
  have hp : p < 3 := by omega
  rw [← part_sum d hp]
  congr 1
  ext i
  rw [mem_Ico, mem_filter, mem_range]
  constructor
  · intro h
    refine ⟨by omega, ?_⟩
    unfold prt
    split_ifs <;> omega
  · rintro ⟨h1, h2⟩
    unfold prt at h2
    split_ifs at h2 <;> omega

end Je05
