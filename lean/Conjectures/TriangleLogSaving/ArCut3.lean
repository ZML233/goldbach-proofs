import Mathlib

open Finset

theorem Conjectures.TriangleLogSaving.ArCut3 : (open scoped Classical in
let rows := fun n : ℕ => (Finset.range n).filter fun q =>
  n < 2 * q ∧ Nat.Prime q ∧ Odd q ∧ Nat.Prime (n - q) ∧ Odd (n - q)
let bit := fun q j : ℕ =>
  if ∃ x : ℕ, x < q ∧ (x * x) % q = (Nat.nth Nat.Prime j) % q then (0 : ℕ) else 1
let m := fun n => (rows n).card
let I := fun n => Finset.range (m n)
let K := fun n => (I n).powerset.filter fun V =>
  ∀ q ∈ rows n, (∑ j ∈ V, bit q j) % 2 = 0
let pos := fun (n : ℕ) (F : Finset ℕ) (q : ℕ) => if q ∈ F then n - q else q
let K' := fun n F => (I n).powerset.filter fun V =>
  ∀ q ∈ rows n, (∑ j ∈ V, bit (pos n F q) j) % 2 = 0
let full := fun n F => ∀ V ∈ (I n).powerset,
  (∀ q ∈ rows n, (∑ j ∈ V, bit (pos n F q) j) % 2 = 0) → V = ∅
∀ (n : ℕ) (F : Finset ℕ), F ⊆ rows n →
  (K n).card ≤ 2 ^ F.card * (K' n F).card ∧
  (full n F → (K n).card ≤ 2 ^ F.card)) := by
  classical
  intro rows bit m I K pos K' full n F _
  let f := fun V : Finset ℕ => F.filter fun q => (∑ j ∈ V, bit (n-q) j) % 2 = 0
  have hf : ∀ V ∈ K n, f V ∈ F.powerset :=
    fun V _ => mem_powerset.mpr (filter_subset _ _)
  have h₀ : (K n).card ≤ 2 ^ F.card * (K' n F).card := by
    rw [mul_comm,← card_powerset]
    apply card_le_mul_card_image_of_maps_to hf
    intro B _
    let S := (K n).filter fun V => f V = B
    rcases S.eq_empty_or_nonempty with he | ⟨W,hW⟩
    · change S.card ≤ _
      simp [he]
    obtain ⟨hw,hfw⟩ := mem_filter.mp hW
    obtain ⟨hw,hw'⟩ := mem_filter.mp hw
    apply card_le_card_of_injOn (fun V => symmDiff V W) _
      (symmDiff_left_injective W).injOn
    intro V hv
    obtain ⟨hv,hfv⟩ := mem_filter.mp hv
    obtain ⟨hv,hv'⟩ := mem_filter.mp hv
    refine mem_filter.mpr ⟨mem_powerset.mpr (symmDiff_subset_union.trans
      (union_subset (mem_powerset.mp hv) (mem_powerset.mp hw))),?_⟩
    intro q hq
    have hh : (∑ j ∈ V, bit (pos n F q) j) % 2 = (∑ j ∈ W, bit (pos n F q) j) % 2 := by
      by_cases h : q ∈ F
      · have hi : q ∈ f V ↔ q ∈ f W := by rw [hfv,hfw]
        simp [f,h] at hi
        simp only [pos, if_pos h]
        omega
      · simp [pos,h,hv' q hq,hw' q hq]
    have hu := sum_union_inter (s₁ := V) (s₂ := W) (f := bit (pos n F q))
    dsimp only
    rw [symmDiff_eq_sup_sdiff_inf]
    change (∑ j ∈ (V ∪ W) \ (V ∩ W), bit (pos n F q) j) % 2 = 0
    have hs := sum_sdiff (f := bit (pos n F q)) (inter_subset_union (s := V) (t := W))
    omega
  refine ⟨h₀,fun h => ?_⟩
  have hh : (K' n F).card ≤ 1 := by
    rw [card_le_one]
    intro V hv W hw
    obtain ⟨hv,hv'⟩ := mem_filter.mp hv
    obtain ⟨hw,hw'⟩ := mem_filter.mp hw
    exact (h V hv hv').trans (h W hw hw').symm
  simpa using h₀.trans (Nat.mul_le_mul_left (2 ^ F.card) hh)
