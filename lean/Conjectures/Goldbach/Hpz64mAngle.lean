import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

theorem Conjectures.Goldbach.Hpz64mAngle : (by
  classical
  exact
    ∀ (n d : ℕ) (b : ℕ → Fin d → ℝ) (f : ℕ → ℝ),
      let I := Finset.range n
      let B := fun i j => ∑ a, b i a * b j a
      (∀ i ∈ I, 0 ≤ f i ∧ B i i ≤ (f i)^2) →
      let G := fun (h : ℕ) =>
        let J := Finset.range (n-h)
        (∑ i ∈ J, f i * f (i+h))^2 - (∑ i ∈ J, B i (i+h))^2
      let D := fun (h : ℕ) => ∑ i ∈ Finset.range (n-h),
        (B i i * B (i+h) (i+h) - (B i (i+h))^2)
      (∀ h ∈ I.erase 0, 0 ≤ D h ∧ D h ≤ G h) ∧
        (∑ i ∈ I, ∑ j ∈ I, (B i i * B j j - (B i j)^2)) ≤
          2 * ∑ h ∈ I.erase 0, G h) := by
  classical
  intro n d b f I B hf G D
  have split (F : ℕ → ℕ → ℝ) (sym : ∀ i j, F i j = F j i) :
      (∑ i ∈ I, ∑ j ∈ I, F i j) =
        (∑ i ∈ I, F i i) + 2 * ∑ h ∈ I.erase 0, ∑ i ∈ Finset.range (n-h), F i (i+h) := by
    let g := fun i j => if i < j then F i j else 0
    have e (i j) : F i j = (if i = j then F i i else 0)+g i j+g j i := by
      rcases lt_trichotomy i j with l|rfl|l
      · simp [g,l,l.ne,not_lt.mpr l.le]
      · simp [g]
      simp [g,l,l.ne',not_lt.mpr l.le,sym j i]
    have r (i) (hi : i ∈ I) :
        (∑ j ∈ I, g i j) = ∑ h ∈ I.erase 0, if i < n-h then F i (i+h) else 0 := by
      unfold g
      rw [← Finset.sum_filter,← Finset.sum_filter]
      have a := Finset.mem_range.mp hi
      apply Finset.sum_bij (fun j _ => j-i)
      · intro j hj
        simp only [Finset.mem_filter,I,Finset.mem_range,Finset.mem_erase] at *
        omega
      · intro j hj k hk
        simp only [Finset.mem_filter,I,Finset.mem_range] at hj hk
        omega
      · intro h hh
        refine ⟨i+h,?_,?_⟩ <;> simp only [Finset.mem_filter,I,Finset.mem_range,Finset.mem_erase] at * <;> omega
      intro j hj
      rw [Nat.add_sub_of_le (Finset.mem_filter.mp hj).2.le]
    have u : (∑ i ∈ I, ∑ j ∈ I, g i j) =
        ∑ h ∈ I.erase 0, ∑ i ∈ Finset.range (n-h), F i (i+h) := by
      rw [Finset.sum_congr rfl r,Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro h _
      rw [← Finset.sum_filter,show I.filter (fun i => i < n-h) = Finset.range (n-h) by
        ext i
        simp [I]
        omega]
    calc
      _ = ∑ i ∈ I, ∑ j ∈ I, ((if i = j then F i i else 0)+g i j+g j i) :=
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => e i j
      _ = _ := by
        simp only [Finset.sum_add_distrib,Finset.sum_ite_eq]
        rw [Finset.sum_comm (f := fun i j => g j i),u,Finset.sum_congr (s₁ := I)
          (f := fun i => if i ∈ I then F i i else 0) rfl (g := fun i => F i i) (by intro i hi;simp [hi])]
        ring
  have cs (i j) : (B i j)^2 ≤ B i i*B j j := by
    simpa only [B,sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (b i) (b j)
  have pos (i) : 0 ≤ B i i := Finset.sum_nonneg fun a _ => mul_self_nonneg _
  have row (h) (_ : h ∈ I.erase 0) : 0 ≤ D h ∧ D h ≤ G h := by
    let J := Finset.range (n-h)
    let u := fun i => f i*f (i+h)
    let v := fun i => B i (i+h)
    have bd (i) (hi : i ∈ J) : 0 ≤ u i ∧ B i i*B (i+h) (i+h) ≤ (u i)^2 := by
      have l := Finset.mem_range.mp hi
      have a := hf i (Finset.mem_range.mpr (by omega))
      have z := hf (i+h) (Finset.mem_range.mpr (by omega))
      unfold u
      rw [mul_pow]
      exact ⟨mul_nonneg a.1 z.1,mul_le_mul a.2 z.2 (pos _) (sq_nonneg _)⟩
    have lim (i) (hi : i ∈ J) : |v i| ≤ u i := by
      have c : v i^2 ≤ u i^2 := (cs _ _).trans (bd i hi).2
      nlinarith [sq_abs (v i),(bd i hi).1]
    have z (i j) (hi : i ∈ J) (hj : j ∈ J) : 0 ≤ u i*u j-v i*v j := by
      apply sub_nonneg.mpr
      apply (le_abs_self _).trans
      rw [abs_mul]
      exact mul_le_mul (lim i hi) (lim j hj) (abs_nonneg _) (bd i hi).1
    refine ⟨Finset.sum_nonneg (fun i _ => sub_nonneg.mpr (cs _ _)),?_⟩
    have e (i) (hi : i ∈ J) :
        B i i*B (i+h) (i+h)-(v i)^2 ≤ ∑ j ∈ J, (u i*u j-v i*v j) := by
      apply le_trans _ (Finset.single_le_sum (fun j hj => z i j hi hj) hi)
      rw [sq]
      exact sub_le_sub (by rw [← sq];exact (bd i hi).2) le_rfl
    have a := Finset.sum_le_sum e
    simp only [Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.sum_mul] at a
    unfold D G
    dsimp only
    rw [Finset.sum_sub_distrib,sq (∑ i ∈ Finset.range (n-h), f i * f (i+h)),sq (∑ i ∈ Finset.range (n-h), B i (i+h))]
    exact a
  refine ⟨row,?_⟩
  have sym (i j) : B i j = B j i := Finset.sum_congr rfl (fun a _ => mul_comm _ _)
  rw [split (fun i j => B i i*B j j-(B i j)^2) (by intro i j;rw [sym i j,mul_comm])]
  simp only [← sq,sub_self,Finset.sum_const_zero,zero_add]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun h hh => (row h hh).2) (by norm_num)
