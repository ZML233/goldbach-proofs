import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

theorem Conjectures.Goldbach.Hpz68mAdaptive : (by
  classical
  exact
    ∀ (n m k : ℕ) (q f : Fin n → ℚ) (S : Fin m → Finset (Fin n))
      (z : Fin m → Fin n → Bool) (c : Fin m → ℚ) (R : ℚ),
      (∀ i, 0 < q i ∧ q i < 1 ∧ 0 < f i) →
      (∀ j, (S j).card ≤ k) →
      let C := fun j => Finset.univ.filter (fun x : Fin n → Bool => ∀ i ∈ S j, x i = z j i)
      (∀ x : Fin n → Bool, ∃! j, x ∈ C j) →
      let W := fun x : Fin n → Bool => ∏ i, if x i then q i else 1-q i
      let Y := fun x : Fin n → Bool => ∏ i, if x i then f i else 1
      let A := fun i => 1-q i+q i*f i
      let B := fun i => 1-q i+q i*(f i)^2
      let r := fun T : Finset (Fin n) => ∏ i ∈ Tᶜ, (A i)^2/B i
      (∀ T : Finset (Fin n), T.card ≤ k → r T ≤ R) →
      let L := ∑ j, ∑ x ∈ C j, W x * (Y x-c j)^2
      let H := (1-R) * ∏ i, B i
      H ≤ L ∧ (H = L ↔ ∀ j, r (S j) = R ∧
        c j = (∏ i ∈ S j, if z j i then f i else 1) * ∏ i ∈ (S j)ᶜ, A i)) := by
  classical

  have cond :
    ∀ (n : ℕ) (q f : Fin n → ℚ) (S : Finset (Fin n)) (z : Fin n → Bool) (c : ℚ),
      (∀ i, 0 < q i ∧ q i < 1 ∧ 0 < f i) →
      let W := fun x : Fin n → Bool => ∏ i, if x i then q i else 1-q i
      let Y := fun x : Fin n → Bool => ∏ i, if x i then f i else 1
      let A := fun i => 1-q i+q i*f i
      let B := fun i => 1-q i+q i*(f i)^2
      let C := Finset.univ.filter (fun x : Fin n → Bool => ∀ i ∈ S, x i = z i)
      let μ := (∏ i ∈ S, if z i then f i else 1) * ∏ i ∈ Sᶜ, A i
      (∑ x ∈ C, W x * (Y x-c)^2) =
        (1-(∏ i ∈ Sᶜ, (A i)^2/B i)) * (∑ x ∈ C, W x * (Y x)^2) +
        (∑ x ∈ C, W x) * (c-μ)^2 := by
  
    intro n q f S z c h W Y A B C μ
    let w := fun i (b : Bool) => if b then q i else 1-q i
    let y := fun i (b : Bool) => if b then f i else 1
    let P := ∏ i ∈ S, w i (z i)
    let F := ∏ i ∈ S, y i (z i)
    have moment (k : ℕ) :
        (∑ x ∈ C, W x * Y x ^ k) = P * F^k * ∏ i ∈ Sᶜ, (1-q i+q i*f i^k) := by
      let g := fun i (b : Bool) => if i ∈ S ∧ b ≠ z i then (0:ℚ) else w i b * y i b ^ k
      have e : (∑ x ∈ C, W x * Y x ^ k) = ∏ i, ∑ b, g i b := by
        rw [Fintype.prod_sum]
        unfold C
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro x _
        split
        next hx =>
          unfold W Y
          rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
          apply Finset.prod_congr rfl
          intro i _
          have hi : ¬(i ∈ S ∧ x i ≠ z i) := fun a => a.2 (hx i a.1)
          simp [g,hi,w,y]
        next hx =>
          push Not at hx
          obtain ⟨i,hi,ne⟩ := hx
          exact (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [g,hi,ne])).symm
      rw [e,← Finset.prod_mul_prod_compl S]
      congr 1
      · unfold P F
        rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
        apply Finset.prod_congr rfl
        intro i hi
        cases hz : z i <;> simp [g,hi,hz]
      · apply Finset.prod_congr rfl
        intro i hi
        simp [g,Finset.mem_compl.mp hi,w,y,add_comm]
    have m0 : (∑ x ∈ C, W x) = P := by simpa using moment 0
    have m1 : (∑ x ∈ C, W x * Y x) = P * μ := by
      simpa [μ,F,y,A,mul_assoc] using moment 1
    have m2 : (∑ x ∈ C, W x * Y x ^ 2) = P * F^2 * ∏ i ∈ Sᶜ, B i := moment 2
    have t : (∏ i ∈ Sᶜ, A i ^ 2 / B i) * (∑ x ∈ C, W x * Y x ^ 2) = P * μ^2 := by
      rw [m2,mul_left_comm,← Finset.prod_mul_distrib]
      have e (i) (_ : i ∈ Sᶜ) : A i ^ 2 / B i * B i = A i ^ 2 :=
        div_mul_cancel₀ _ (ne_of_gt (add_pos_of_pos_of_nonneg (sub_pos.mpr (h i).2.1)
          (mul_nonneg (h i).1.le (sq_nonneg _))))
      rw [Finset.prod_congr rfl e,Finset.prod_pow]
      change _ = P * (F * ∏ i ∈ Sᶜ, A i)^2
      ring
    have e (x) : W x * (Y x-c)^2 = W x * Y x ^ 2 - 2*c*(W x*Y x) + c^2*W x := by ring
    simp_rw [e,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum]
    rw [sub_mul,one_mul,t,m0,m1]
    ring
  intro n m k q f S z c R h ks C partition W Y A B r bound L H
  let μ := fun j => (∏ i ∈ S j, if z j i then f i else 1) * ∏ i ∈ (S j)ᶜ, A i
  let D := fun j => ∑ x ∈ C j, W x * Y x ^ 2
  let E := fun j => ∑ x ∈ C j, W x * (Y x - c j)^2
  have dp (j) : 0 < D j ∧ 0 < ∑ x ∈ C j, W x := by
    have ne : (C j).Nonempty := ⟨z j,by simp [C]⟩
    have wp (x) : 0 < W x := Finset.prod_pos fun i _ => by
      split
      · exact (h i).1
      · exact sub_pos.mpr (h i).2.1
    have yp (x) : 0 < Y x := Finset.prod_pos fun i _ => by
      split
      · exact (h i).2.2
      · exact one_pos
    exact ⟨Finset.sum_pos (fun x _ => mul_pos (wp x) (pow_pos (yp x) _)) ne,
      Finset.sum_pos (fun x _ => wp x) ne⟩
  have total : (∑ j, D j) = ∏ i, B i := by
    have all : Finset.univ.biUnion C = Finset.univ := by
      ext x
      obtain ⟨j,hj,_⟩ := partition x
      exact iff_of_true (Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,hj⟩) (Finset.mem_univ _)
    unfold D
    rw [← Finset.sum_biUnion (by
      intro i _ j _ hij
      exact Finset.disjoint_left.mpr fun x hi hj => hij ((partition x).unique hi hj)), all]
    let g := fun i (b : Bool) => (if b then q i else 1-q i) * (if b then f i else 1)^2
    have eq (i) : B i = ∑ b, g i b := by simp [B,g,add_comm]
    simp_rw [eq]
    rw [Fintype.prod_sum]
    simp only [g,Finset.prod_mul_distrib,Finset.prod_pow,Y,W]
  have sub (j) : E j - (1-R)*D j =
      (R-r (S j))*D j + (∑ x ∈ C j, W x) * (c j-μ j)^2 := by
    have eq : E j = (1-r (S j))*D j + (∑ x ∈ C j, W x) * (c j-μ j)^2 :=
      cond n q f (S j) (z j) (c j) h
    rw [eq]
    ring
  have le (j) (_ : j ∈ Finset.univ) : (1-R)*D j ≤ E j := by
    rw [← sub_nonneg, sub]
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr (bound _ (ks j))) (dp j).1.le)
      (mul_nonneg (dp j).2.le (sq_nonneg _))
  have hh : H = ∑ j, (1-R)*D j := by rw [← Finset.mul_sum,total]
  change H ≤ ∑ j, E j ∧ (H = ∑ j, E j ↔ ∀ j, r (S j) = R ∧ c j = μ j)
  rw [hh]
  refine ⟨Finset.sum_le_sum le,?_⟩
  rw [Finset.sum_eq_sum_iff_of_le le]
  simp only [Finset.mem_univ,forall_const]
  apply forall_congr'
  intro j
  rw [eq_comm,← sub_eq_zero,sub,add_eq_zero_iff_of_nonneg
    (mul_nonneg (sub_nonneg.mpr (bound _ (ks j))) (dp j).1.le)
    (mul_nonneg (dp j).2.le (sq_nonneg _))]
  simp [(dp j).1.ne',(dp j).2.ne',sub_eq_zero]
  exact fun _ => eq_comm
