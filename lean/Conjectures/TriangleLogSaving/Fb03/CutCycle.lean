import Conjectures.TriangleLogSaving.Fb03.CutBase

noncomputable section
namespace Rect
open Finset Filter
open scoped Classical BigOperators

variable {X n : ℕ}

private theorem cut_square_subset {α : Type} {s I : Finset α}
    (hs : s ⊆ I) (f : α → ℝ) :
    (∑ i ∈ s, f i)^2 ≤ (I.card : ℝ) * ∑ i ∈ I, (f i)^2 := by
  refine (sq_sum_le_card_mul_sum_sq (s := s) (f := f)).trans ?_
  exact mul_le_mul (by exact_mod_cast card_le_card hs)
    (sum_le_sum_of_subset_of_nonneg hs fun i _ _ => sq_nonneg (f i))
    (sum_nonneg fun i _ => sq_nonneg (f i)) (by positivity)

private theorem cut_cycle_expand (I : Finset ℕ) (A : ℕ → ℕ → ℝ) :
    (∑ p ∈ I ×ˢ I, (∑ j ∈ I, A p.1 j * A p.2 j)^2) =
      (I.card : ℝ)^4 * (𝔼 i ∈ I, 𝔼 u ∈ I, 𝔼 j ∈ I, 𝔼 v ∈ I,
       A i j * A u j * A i v * A u v) := by
  rw [sum_product, show (I.card : ℝ)^4 =
    (I.card : ℝ) * (I.card * (I.card * I.card)) by ring]
  simp only [mul_assoc, card_mul_expect, mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun u _ => ?_
  rw [sq, sum_mul_sum]
  simp only [mul_assoc]

-- Apply Cauchy first to the columns, then to ordered pairs of rows.
private theorem cut_rectangle (f : Z X → ℝ) (z : Z X) {s t : Finset ℕ}
    (hs : s ⊆ range (Y X)) (ht : t ⊆ range (Y X)) :
    (∑ i ∈ s, ∑ j ∈ t, row f z i j)^4 ≤ (Y X : ℝ)^8 * cycle f z := by
  let I := range (Y X)
  let A := row f z
  let B := fun p : ℕ × ℕ => ∑ j ∈ I, A p.1 j * A p.2 j
  have h1 : (∑ i ∈ s, ∑ j ∈ t, A i j)^2 ≤
      (I.card : ℝ) * ∑ p ∈ s ×ˢ s, B p := by
    rw [sum_comm]
    refine (cut_square_subset ht (fun j => ∑ i ∈ s, A i j)).trans_eq ?_
    unfold B
    rw [sum_comm (s := s ×ˢ s) (t := I)]
    simp only [I, sum_product, sq, sum_mul_sum]
  have h2 := cut_square_subset (show s ×ˢ s ⊆ I ×ˢ I from
    fun p hp => mem_product.mpr ⟨hs (mem_product.mp hp).1, hs (mem_product.mp hp).2⟩) B
  calc
    _ = ((∑ i ∈ s, ∑ j ∈ t, A i j)^2)^2 := by rw [← pow_mul]
    _ ≤ ((I.card : ℝ) * ∑ p ∈ s ×ˢ s, B p)^2 :=
      pow_le_pow_left₀ (sq_nonneg _) h1 _
    _ = (I.card : ℝ)^2 * (∑ p ∈ s ×ˢ s, B p)^2 := by rw [mul_pow]
    _ ≤ (I.card : ℝ)^2 * ((I ×ˢ I).card * ∑ p ∈ I ×ˢ I, (B p)^2) :=
      mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
    _ = _ := by
      unfold B
      rw [cut_cycle_expand, card_product, Nat.cast_mul]
      change (I.card : ℝ)^2 * (I.card * I.card * ((I.card : ℝ)^4 * cycle f z)) = _
      rw [show I.card = Y X from card_range _]
      ring

-- Translation keeps each local congruence unchanged.
private theorem cut_translated {a b : ℕ} (hab : a*b ≤ n) (Q : ℕ) :
    model Q n (a,b) = model Q (n-a*b) (0,0) := by
  apply sum_congr rfl
  intro q _
  simp only [atom]
  split
  · apply prod_congr rfl
    intro p _
    have h : n % p = (a*b) % p ↔ (n-a*b) % p = (0*0) % p := by
      rw [zero_mul, eq_comm (a := n % p)]
      exact (Nat.modEq_iff_dvd' hab).trans Nat.modEq_zero_iff_dvd.symm
    simp only [loc, h]
  · rfl

private theorem cut_bounds (hn : n ∈ E X) {a b : ℕ} (ha : a ∈ P n) (hb : b ∈ M n) :
    a*b ≤ n ∧ n-a*b ∈ Ioc ((2*X)/4-1) (2*X) := by
  have hx := mem_Ico.mp (mem_filter.mp hn).1
  have ha' := (mem_filter.mp ha).2.2.2
  have hb' := (mem_filter.mp hb).2.2.2
  have h : 5 * (a*b) ≤ 2*n := by
    apply (Nat.pow_le_pow_iff_left (by decide : (2:ℕ) ≠ 0)).mp
    calc
      _ = (25*a^2) * b^2 := by ring
      _ ≤ 4*n * n := Nat.mul_le_mul ha' hb'
      _ = _ := by ring
  rw [mem_Ioc]
  omega

private theorem cut_core_row (hn : n ∈ E X) {a b : ℕ} (ha : a ∈ P n) (hb : b ∈ M n) :
    core X n (a,b) = row (signal X) (n : Z X) a b := by
  obtain ⟨h, h'⟩ := cut_bounds hn ha hb
  have hlt : n-a*b < 4*X+1 := by have := (mem_Ioc.mp h').2; omega
  unfold row signal
  rw [← Nat.cast_mul, ← Nat.cast_sub h, ZMod.val_natCast_of_lt hlt, ite_eq_left h']
  simp only [core, F, cut_translated h]
  split <;> simp

private theorem cut_subsets (hn : n ∈ E X) :
    P n ⊆ range (Y X) ∧ M n ⊆ range (Y X) := by
  have hx := mem_Ico.mp (mem_filter.mp hn).1
  constructor
  · intro a ha
    apply mem_range.mpr
    apply Nat.lt_succ_of_le
    apply Nat.le_sqrt.mpr
    have ha' := (mem_filter.mp ha).2.2.2
    rw [← sq]
    omega
  · intro b hb
    apply mem_range.mpr
    apply Nat.lt_succ_of_le
    apply Nat.le_sqrt.mpr
    have hb' := (mem_filter.mp hb).2.2.2
    rw [← sq]
    omega

-- Extend the constrained cut norm by zero on the remaining residues.
private def cut_window (X : ℕ) (z : Z X) : ℝ :=
  if z.val ∈ E X then normCut z.val (core X z.val) else 0

private theorem cut_point (z : Z X) :
    (cut_window X z)^4 ≤ (Y X : ℝ)^8 * cycle (signal X) z := by
  have h0 : (0 : ℝ)^4 ≤ (Y X : ℝ)^8 * cycle (signal X) z := by
    simpa using cut_rectangle (signal X) z (empty_subset _) (empty_subset _)
  unfold cut_window
  split
  case isFalse => exact h0
  case isTrue hn =>
    unfold normCut
    split
    case isFalse => exact h0
    case isTrue hs =>
      obtain ⟨p, hp, he⟩ := exists_mem_eq_sup' hs
        (fun p => |∑ x ∈ p.1 ×ˢ p.2, core X z.val x|)
      obtain ⟨hp1, hp2⟩ := mem_product.mp hp
      have ha := mem_powerset.mp hp1
      have hb := mem_powerset.mp hp2
      have hrow : (∑ x ∈ p.1 ×ˢ p.2, core X z.val x) =
          ∑ i ∈ p.1, ∑ j ∈ p.2, row (signal X) z i j := by
        rw [sum_product]
        refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
        rw [cut_core_row hn (ha hi) (hb hj), ZMod.natCast_zmod_val]
      rw [he, hrow, Even.pow_abs (show Even 4 by decide)]
      exact cut_rectangle _ _ (ha.trans (cut_subsets hn).1) (hb.trans (cut_subsets hn).2)

private theorem cut_window_sum (X : ℕ) :
    (∑ n ∈ E X, normCut n (core X n)) = ∑ z : Z X, cut_window X z := by
  have hv (n : ℕ) (hn : n ∈ E X) : (n : Z X).val = n := by
    apply ZMod.val_natCast_of_lt
    have := (mem_Ico.mp (mem_filter.mp hn).1).2
    omega
  unfold cut_window
  rw [← sum_filter]
  refine sum_bij' (fun n _ => (n : Z X)) (fun z _ => z.val) ?_ ?_ hv ?_ ?_
  · intro n hn
    exact mem_filter.mpr ⟨mem_univ _, by rw [hv n hn]; exact hn⟩
  · exact fun _ hz => (mem_filter.mp hz).2
  · exact fun z _ => ZMod.natCast_zmod_val z
  · intro n hn
    rw [hv n hn]

private theorem cut_sum_fourth {α : Type} [Fintype α] (f : α → ℝ) :
    (∑ i, f i)^4 ≤ (Fintype.card α : ℝ)^3 * ∑ i, (f i)^4 := by
  have h := sq_sum_le_card_mul_sum_sq (s := univ) (f := f)
  have h' := sq_sum_le_card_mul_sum_sq (s := univ) (f := fun i => (f i)^2)
  rw [card_univ] at h h'
  calc
    _ = ((∑ i, f i)^2)^2 := by rw [← pow_mul]
    _ ≤ ((Fintype.card α : ℝ) * ∑ i, (f i)^2)^2 :=
      pow_le_pow_left₀ (sq_nonneg _) h _
    _ = (Fintype.card α : ℝ)^2 * (∑ i, (f i)^2)^2 := by rw [mul_pow]
    _ ≤ (Fintype.card α : ℝ)^2 *
        (Fintype.card α * ∑ i, ((f i)^2)^2) :=
      mul_le_mul_of_nonneg_left h' (sq_nonneg _)
    _ = _ := by
      simp only [← pow_mul, show 2 * 2 = 4 by rfl]
      ring

theorem to_cycle : ∀ᶠ X : ℕ in atTop,
   (∑ n ∈ E X, normCut n (core X n))^4 ≤
     ((Y X:ℝ)^2 * ((4*X+1:ℕ):ℝ))^4 * (𝔼 z, cycle (signal X) z) := by
  refine Eventually.of_forall fun X => ?_
  rw [cut_window_sum]
  refine (cut_sum_fourth (cut_window X)).trans ?_
  calc
    _ ≤ (Fintype.card (Z X) : ℝ)^3 *
        ∑ z : Z X, (Y X : ℝ)^8 * cycle (signal X) z :=
      mul_le_mul_of_nonneg_left (sum_le_sum fun z _ => cut_point z) (by positivity)
    _ = _ := by
      rw [← mul_sum, ← Fintype.card_mul_expect, ZMod.card]
      ring

end Rect
end
