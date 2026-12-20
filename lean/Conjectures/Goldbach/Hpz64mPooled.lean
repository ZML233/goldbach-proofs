import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

theorem Conjectures.Goldbach.Hpz64mPooled : (by
  classical
  exact
    ∀ (n d M : ℕ) (T : Finset ℕ) (q : ℝ) (b : ℕ → Fin d → ℝ) (f r : ℕ → ℝ),
      0 < q → q ≤ 1 → (∀ k ∈ T, k ≤ M) →
      let I := Finset.range n
      (∀ i ∈ I, 0 ≤ f i ∧ (∑ a, (b i a)^2) ≤ (f i)^2) →
      let C := fun (x y : ℕ → ℝ) (k : ℕ) =>
        ∑ i ∈ I, if i ≤ k ∧ k-i < n then x i * y (k-i) else 0
      let E := fun (x : ℕ → ℝ) => ∑ i ∈ I, (q^i * x i)^2
      let H := fun (x : ℕ → ℝ) =>
        (∑ k ∈ Finset.range (2*n), (q^k * C x x k)^2) - (E x)^2
      let B := fun (i j : ℕ) => ∑ a, (q^i * b i a) * (q^j * b j a)
      let D := ∑ i ∈ I, ∑ j ∈ I, (B i i * B j j - (B i j)^2)
      let L := ∑ k ∈ T, ∑ a, (C (fun i => b i a) r k)^2
      (max 0 (q^(2*M)*L - (∑ i ∈ I, B i i)*E r))^2 ≤ (H f-D) * H r) := by
  classical
  have angle :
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
          2 * ∑ h ∈ I.erase 0, G h := by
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
  have lag :
    ∀ (n d : ℕ) (b : ℕ → Fin d → ℝ) (r : ℕ → ℝ),
      let I := Finset.range n
      let U := fun h => ∑ i ∈ Finset.range (n-h), ∑ a, b i a * b (i+h) a
      let V := fun h => ∑ i ∈ Finset.range (n-h), r i * r (i+h)
      let C := fun (k : ℕ) (a : Fin d) => ∑ i ∈ I, if i ≤ k ∧ k-i < n then b i a * r (k-i) else 0
      (∑ k ∈ Finset.range (2*n), ∑ a, (C k a)^2) =
        U 0 * V 0 + 2 * ∑ h ∈ I.erase 0, U h * V h := by
    intro n d b r I U V C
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
    let T := Finset.range (2*n)
    let P := fun i k => if i ≤ k ∧ k-i < n then r (k-i) else 0
    let B := fun i j => ∑ a, b i a*b j a
    let F := fun i j => B i j * ∑ k ∈ T, P i k*P j k
    have sym (i j) : F i j = F j i := by
      unfold F B
      congr 1
      · exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
      exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    have one (i h) (hi : i+h < n) : F i (i+h) = B i (i+h)*V h := by
      unfold F
      congr 1
      let A := T.filter fun k => i+h ≤ k ∧ k-i < n
      have l : (∑ k ∈ T, P i k*P (i+h) k) = ∑ k ∈ A, r (k-i)*r (k-(i+h)) := by
        unfold A
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro k _
        unfold P
        split_ifs <;> first | rfl | omega | simp
      rw [l]
      unfold V
      apply Finset.sum_bij (fun k _ => k-(i+h))
      · intro k hk
        simp only [A,T,Finset.mem_filter,Finset.mem_range] at *
        omega
      · intro k hk j hj
        simp only [A,T,Finset.mem_filter,Finset.mem_range] at hk hj
        omega
      · intro j hj
        refine ⟨j+(i+h),?_,?_⟩ <;> simp only [A,T,Finset.mem_filter,Finset.mem_range] at * <;> omega
      intro k hk
      have := (Finset.mem_filter.mp hk).2.1
      rw [show k-(i+h)+h=k-i by omega,mul_comm]
    have lags (h) : (∑ i ∈ Finset.range (n-h), F i (i+h)) = U h*V h := by
      unfold U
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun i hi => one i h (by have := Finset.mem_range.mp hi;omega)
    have z := lags 0
    simp only [Nat.sub_zero,Nat.add_zero] at z
    have e (k a) : C k a = ∑ i ∈ I, b i a*P i k := by
      simp only [P,C,mul_ite,mul_zero]
    have row (k) : (∑ a, C k a^2) = ∑ i ∈ I, ∑ j ∈ I, B i j*(P i k*P j k) := by
      simp only [e,sq,Finset.sum_mul,Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      unfold B
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro a _
      ring
    simp_rw [row]
    rw [Finset.sum_comm]
    have collapse (i) : (∑ k ∈ T, ∑ j ∈ I, B i j*(P i k*P j k)) = ∑ j ∈ I, F i j := by
      rw [Finset.sum_comm]
      simp only [F,Finset.mul_sum]
    change (∑ i ∈ I, ∑ k ∈ T, ∑ j ∈ I, B i j*(P i k*P j k)) = _
    simp_rw [collapse]
    rw [split F sym,show (∑ i ∈ I, F i i)=U 0*V 0 from z]
    simp_rw [lags]
  intro n d M T q b f r qp qu ht I hf C E H B D L
  let R := fun (x : ℕ → ℝ) i => q^i*x i
  let A := fun i a => q^i*b i a
  let J := I.erase 0
  let U := fun h => ∑ i ∈ Finset.range (n-h), B i (i+h)
  let V := fun (x : ℕ → ℝ) h => ∑ i ∈ Finset.range (n-h), R x i*R x (i+h)
  have shift (x y : ℕ → ℝ) (k) : C (R x) (R y) k = q^k*C x y k := by
    unfold C
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    split
    next h =>
      unfold R
      rw [show q^k=q^i*q^(k-i) by rw [← pow_add,Nat.add_sub_of_le h.1]]
      ring
    exact (mul_zero _).symm
  have sq (x) : H x = 2 * ∑ h ∈ J, V x h^2 := by
    have eq := lag n 1 (fun i _ => R x i) (R x)
    have e (k) : (∑ i ∈ Finset.range n, if i ≤ k ∧ k-i < n then R x i * R x (k-i) else 0) =
        q^k*C x x k := shift x x k
    simp only [e,Fintype.sum_unique,add_zero,Nat.sub_zero] at eq
    unfold H E
    unfold V J I R
    unfold R at eq
    simp only [sq]
    simp only [sq] at eq
    linarith
  have energy : D ≤ 2 * ∑ h ∈ J, (V f h^2-U h^2) := by
    refine (angle n d A (R f) ?_).2
    intro i hi
    refine ⟨mul_nonneg (pow_nonneg qp.le _) (hf i hi).1,?_⟩
    unfold A R
    simp only [← pow_two,mul_pow,← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hf i hi).2 (sq_nonneg _)
  have right : 2*(∑ h ∈ J, U h^2) ≤ H f-D := by
    rw [sq]
    rw [Finset.sum_sub_distrib] at energy
    linarith
  let W := fun k => ∑ a, (q^k*C (fun i => b i a) r k)^2
  have wp (k) : 0 ≤ W k := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have sum : (∑ k ∈ Finset.range (2*n), W k) =
      (∑ i ∈ I, B i i)*E r + 2 * ∑ h ∈ J, U h*V r h := by
    have eq := lag n d A (R r)
    have e (k a) : (∑ i ∈ Finset.range n, if i ≤ k ∧ k-i < n then A i a * R r (k-i) else 0) =
        q^k*C (fun i => b i a) r k := shift (fun i => b i a) r k
    simp only [e,add_zero,Nat.sub_zero,← pow_two] at eq
    simpa only [W,E,U,V,B,A,J,I,R,pow_two] using eq
  have low : q^(2*M)*L ≤ ∑ k ∈ Finset.range (2*n), W k := by
    unfold L
    rw [Finset.mul_sum]
    let Z := T.filter fun k => k < 2*n
    have e : (∑ k ∈ T, W k) = ∑ k ∈ Z, W k := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro k hk h
      have t : ¬ k < 2*n := fun u => h (Finset.mem_filter.mpr ⟨hk,u⟩)
      apply Finset.sum_eq_zero
      intro a _
      have eq : C (fun i => b i a) r k = 0 := by
        apply Finset.sum_eq_zero
        intro i hi
        have m := Finset.mem_range.mp hi
        split <;> first | rfl | omega
      simp [eq]
    have le : Z ⊆ Finset.range (2*n) := fun i hi => Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
    apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg le (f := W) (fun i _ _ => wp i))
    rw [← e]
    apply Finset.sum_le_sum
    intro k hk
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro a _
    rw [mul_pow,← pow_mul q k 2,mul_comm k 2]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one qp.le qu (Nat.mul_le_mul_left 2 (ht k hk))) (sq_nonneg _)
  rw [sum] at low
  have u := Finset.sum_mul_sq_le_sq_mul_sq J U (V r)
  have p : 0 ≤ 2*(∑ h ∈ J, U h^2) := mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have r0 : 0 ≤ H r := by
    rw [sq]
    exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  apply le_trans _ (mul_le_mul_of_nonneg_right right r0)
  rw [sq]
  rcases le_total (q^(2*M)*L-(∑ i ∈ I, B i i)*E r) 0 with a|a
  · rw [max_eq_left a,zero_pow (by decide : 2 ≠ 0)]
    rw [← sq]
    exact mul_nonneg p r0
  rw [max_eq_right a]
  apply (pow_le_pow_left₀ a (show q^(2*M)*L-(∑ i ∈ I, B i i)*E r ≤ 2*∑ h ∈ J, U h*V r h by linarith) 2).trans
  linarith
