import Mathlib

namespace PasCut2Aux

open scoped Classical

private lemma zmod2_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma zmod2_cast_eq_zero_iff (k : ℕ) : ((k : ZMod 2) = 0) ↔ k % 2 = 0 := by
  rw [ZMod.natCast_eq_zero_iff, Nat.dvd_iff_mod_eq_zero]

private lemma zmod2_cast_eq_one_iff (k : ℕ) : ((k : ZMod 2) = 1) ↔ Odd k := by
  rw [Nat.odd_iff]
  have h0 := zmod2_cast_eq_zero_iff k
  rcases zmod2_eq_zero_or_one (k : ZMod 2) with h | h
  · rw [h]
    have hm : k % 2 = 0 := h0.mp h
    simp [hm]
  · rw [h]
    have hm : k % 2 ≠ 0 := fun h' => by
      have : (k : ZMod 2) = 0 := h0.mpr h'
      rw [h] at this; exact one_ne_zero this
    have hlt : k % 2 < 2 := Nat.mod_lt k (by omega)
    simp [show k % 2 = 1 by omega]

private lemma sum_indicator_eq_sum {m : ℕ} (f : ℕ → ℕ) (V : Finset ℕ) (hV : V ⊆ Finset.range m) :
    (∑ j : Fin m, (f j.val : ZMod 2) * (if j.val ∈ V then (1 : ZMod 2) else 0)) =
      ((∑ j ∈ V, f j : ℕ) : ZMod 2) := by
  rw [Nat.cast_sum]
  have h1 : (∑ j : Fin m, (f j.val : ZMod 2) * (if j.val ∈ V then (1 : ZMod 2) else 0)) =
      ∑ j ∈ (Finset.univ : Finset (Fin m)).filter (fun j => j.val ∈ V), (f j.val : ZMod 2) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> simp
  rw [h1]
  refine Finset.sum_bij (fun j _ => j.val) ?_ ?_ ?_ ?_
  · intro j hj; exact (Finset.mem_filter.mp hj).2
  · intro j₁ _ j₂ _ h; exact Fin.ext h
  · intro k hk
    have hkm : k < m := Finset.mem_range.mp (hV hk)
    exact ⟨⟨k, hkm⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩, rfl⟩
  · intro _ _; rfl

private lemma sum_indicator_card {m : ℕ} (V : Finset ℕ) (hV : V ⊆ Finset.range m) :
    (∑ j : Fin m, (if j.val ∈ V then (1 : ZMod 2) else 0)) = (V.card : ZMod 2) := by
  have h := sum_indicator_eq_sum (fun _ => 1) V hV
  simpa using h

private lemma recov_iff (rows : Finset ℕ) (bit : ℕ → ℕ → ℕ) (m : ℕ) (F : Finset ℕ) :
    (∀ (x y : Fin m → ZMod 2),
      (∀ q ∈ rows,
        (∑ j : Fin m, (bit q j.val : ZMod 2) * x j) =
        (∑ j : Fin m, (bit q j.val : ZMod 2) * y j)) →
      (∀ j : Fin m, j.val ∈ F → x j = y j) →
      (∑ j : Fin m, x j) = (∑ j : Fin m, y j)) ↔
    (∀ V ∈ (Finset.range m).powerset.filter (fun V => ∀ q ∈ rows, (∑ j ∈ V, bit q j) % 2 = 0),
      Odd V.card → ¬ Disjoint V F) := by
  constructor
  · intro hrec V hV hodd hdisj
    simp only [Finset.mem_filter, Finset.mem_powerset] at hV
    rcases hV with ⟨hVsub, hVker⟩
    let x : Fin m → ZMod 2 := fun j => if j.val ∈ V then 1 else 0
    have hAx : ∀ q ∈ rows, (∑ j : Fin m, (bit q j.val : ZMod 2) * x j) =
        (∑ j : Fin m, (bit q j.val : ZMod 2) * (0 : Fin m → ZMod 2) j) := by
      intro q hq
      simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero]
      dsimp only [x]
      rw [sum_indicator_eq_sum (bit q) V hVsub, zmod2_cast_eq_zero_iff]
      exact hVker q hq
    have hF : ∀ j : Fin m, j.val ∈ F → x j = (0 : Fin m → ZMod 2) j := by
      intro j hjF
      have hjV : j.val ∉ V := Finset.disjoint_right.mp hdisj hjF
      simp [x, hjV]
    have hsum := hrec x 0 hAx hF
    simp only [Pi.zero_apply, Finset.sum_const_zero] at hsum
    dsimp only [x] at hsum
    rw [sum_indicator_card V hVsub] at hsum
    have h1 : (V.card : ZMod 2) = 1 := (zmod2_cast_eq_one_iff V.card).mpr hodd
    rw [h1] at hsum
    exact one_ne_zero hsum
  · intro hhit x y hA hF
    let z : Fin m → ZMod 2 := fun j => x j - y j
    let V : Finset ℕ := (Finset.range m).filter (fun k => ∃ h : k < m, z ⟨k, h⟩ = 1)
    have hVsub : V ⊆ Finset.range m := Finset.filter_subset _ _
    have hz_eq : ∀ j : Fin m, z j = if j.val ∈ V then (1 : ZMod 2) else 0 := by
      intro j
      rcases zmod2_eq_zero_or_one (z j) with h0 | h1
      · have hnj : j.val ∉ V := by
          simp only [V, Finset.mem_filter, Finset.mem_range]
          rintro ⟨_, hlt, heq⟩
          have : (⟨j.val, hlt⟩ : Fin m) = j := Fin.ext rfl
          rw [this, h0] at heq
          exact zero_ne_one heq
        simp [h0, hnj]
      · have hj : j.val ∈ V := by
          simp only [V, Finset.mem_filter, Finset.mem_range]
          exact ⟨j.isLt, j.isLt, h1⟩
        simp [h1, hj]
    have hVker : V ∈ (Finset.range m).powerset.filter (fun V => ∀ q ∈ rows, (∑ j ∈ V, bit q j) % 2 = 0) := by
      simp only [Finset.mem_filter, Finset.mem_powerset]
      refine ⟨hVsub, fun q hq => ?_⟩
      rw [← zmod2_cast_eq_zero_iff, ← sum_indicator_eq_sum (bit q) V hVsub]
      have hsub : (∑ j : Fin m, (bit q j.val : ZMod 2) * (if j.val ∈ V then (1 : ZMod 2) else 0)) =
          (∑ j : Fin m, (bit q j.val : ZMod 2) * x j) - (∑ j : Fin m, (bit q j.val : ZMod 2) * y j) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← hz_eq j]
        dsimp only [z]
        ring
      rw [hsub, hA q hq, sub_self]
    have hdisj : Disjoint V F := by
      rw [Finset.disjoint_left]
      intro k hkV hkF
      simp only [V, Finset.mem_filter, Finset.mem_range] at hkV
      rcases hkV with ⟨_, hlt, h1⟩
      have heq := hF ⟨k, hlt⟩ hkF
      dsimp only [z] at h1
      rw [heq, sub_self] at h1
      exact zero_ne_one h1
    have hnotodd : ¬ Odd V.card := fun hodd => hhit V hVker hodd hdisj
    have hcard0 : (V.card : ZMod 2) = 0 := by
      rcases zmod2_eq_zero_or_one (V.card : ZMod 2) with h0 | h1
      · exact h0
      · exact False.elim (hnotodd ((zmod2_cast_eq_one_iff V.card).mp h1))
    have hzsum : (∑ j : Fin m, z j) = 0 := by
      calc (∑ j : Fin m, z j)
          = ∑ j : Fin m, (if j.val ∈ V then (1 : ZMod 2) else 0) :=
            Finset.sum_congr rfl fun j _ => hz_eq j
        _ = (V.card : ZMod 2) := sum_indicator_card V hVsub
        _ = 0 := hcard0
    have hsub : (∑ j : Fin m, x j) - (∑ j : Fin m, y j) = 0 := by
      rw [← Finset.sum_sub_distrib]
      exact hzsum
    exact sub_eq_zero.mp hsub

end PasCut2Aux

theorem Conjectures.TriangleLogSaving.PasCut2 : (open scoped Classical in
let rows := fun n : ℕ => (Finset.range n).filter fun q =>
  n < 2 * q ∧ Nat.Prime q ∧ Odd q ∧ Nat.Prime (n - q) ∧ Odd (n - q)
let bit := fun q j : ℕ =>
  if ∃ x : ℕ, x < q ∧ (x * x) % q = (Nat.nth Nat.Prime j) % q then (0 : ℕ) else 1
let m := fun n => (rows n).card
let K := fun n => (Finset.range (m n)).powerset.filter fun V =>
  ∀ q ∈ rows n, (∑ j ∈ V, bit q j) % 2 = 0
let recov := fun (n : ℕ) (F : Finset ℕ) =>
  ∀ (x y : Fin (m n) → ZMod 2),
    (∀ q ∈ rows n,
      (∑ j : Fin (m n), (bit q j.val : ZMod 2) * x j) =
      (∑ j : Fin (m n), (bit q j.val : ZMod 2) * y j)) →
    (∀ j : Fin (m n), j.val ∈ F → x j = y j) →
    (∑ j : Fin (m n), x j) = (∑ j : Fin (m n), y j)
(∀ (n : ℕ) (F : Finset ℕ),
  recov n F ↔ ∀ V ∈ K n, Odd V.card → ¬ Disjoint V F) ∧
(∀ (n j₁ j₂ : ℕ),
  (¬ recov n {j₁} ∧ ¬ recov n {j₂} ∧ recov n {j₁, j₂}) ↔
    (∃ V₁ ∈ K n, Odd V₁.card ∧ j₁ ∉ V₁) ∧
    (∃ V₂ ∈ K n, Odd V₂.card ∧ j₂ ∉ V₂) ∧
    (∀ V ∈ K n, Odd V.card → j₁ ∈ V ∨ j₂ ∈ V))) := by
  intro rows bit m K recov
  have h1 : ∀ (n : ℕ) (F : Finset ℕ), recov n F ↔ ∀ V ∈ K n, Odd V.card → ¬ Disjoint V F :=
    fun n F => PasCut2Aux.recov_iff (rows n) bit (m n) F
  refine ⟨h1, ?_⟩
  intro n j₁ j₂
  rw [h1 n {j₁}, h1 n {j₂}, h1 n {j₁, j₂}]
  simp only [Finset.disjoint_singleton_right, Finset.disjoint_insert_right, not_forall, not_not,
    not_and, or_iff_not_imp_left, exists_prop]
