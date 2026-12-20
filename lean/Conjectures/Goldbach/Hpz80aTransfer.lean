import Mathlib

/- Based on the layered-chain statement and hint of L-goldbach-hpz80a-transfer.
   A rowwise multilinear expansion suffices, without ordering the interior vertices. -/
namespace Hpz80aTransfer

open Matrix Finset

variable {n k : ℕ}

private lemma rows_inj (A : Matrix (Fin n) (Fin n) ℤ) (s t : Fin k → Fin n)
    (h : (A.submatrix s t).det ≠ 0) : Function.Injective s := by
  intro i j hij
  by_contra hn
  apply h
  exact det_zero_of_row_eq hn (by funext l; simp [hij])

private lemma extract (A B : Matrix (Fin n) (Fin n) ℤ) (s t : Fin k → Fin n)
    (h : ((A * B).submatrix s t).det ≠ 0) :
    ∃ q : Fin k → Fin n, (B.submatrix q t).det ≠ 0 ∧ ∀ i, A (s i) (q i) ≠ 0 := by
  classical
  let g := fun (i : Fin k) (a : Fin n) (j : Fin k) => A (s i) a * B a (t j)
  have mat : (A * B).submatrix s t = of (fun i => ∑ a, g i a) := by
    ext i j
    simp [g, Matrix.mul_apply, Finset.sum_apply]
  rw [mat] at h
  let L := (detRowAlternating (n := Fin k) (R := ℤ)).toMultilinearMap
  change L (fun i => ∑ a, g i a) ≠ 0 at h
  rw [L.map_sum (α := fun _ => Fin n) g] at h
  obtain ⟨q, _, hq⟩ := exists_ne_zero_of_sum_ne_zero h
  change (of fun i j => A (s i) (q i) * B (q i) (t j)).det ≠ 0 at hq
  have hn : (∏ i, A (s i) (q i)) * (B.submatrix q t).det ≠ 0 := by
    rw [← det_mul_column]
    exact hq
  exact ⟨q, right_ne_zero_of_mul hn, fun i =>
    prod_ne_zero_iff.mp (left_ne_zero_of_mul hn) i (mem_univ _)⟩

private lemma base (s t : Fin k → Fin n) :
    ((1 : Matrix (Fin n) (Fin n) ℤ).submatrix s t).det ≠ 0 ↔
      Function.Injective s ∧ ∃ σ : Equiv.Perm (Fin k), s = t ∘ σ := by
  classical
  constructor
  · intro h
    refine ⟨rows_inj _ _ _ h, ?_⟩
    rw [det_apply'] at h
    obtain ⟨σ, _, hσ⟩ := exists_ne_zero_of_sum_ne_zero h
    refine ⟨σ.symm, ?_⟩
    funext i
    have ht := prod_ne_zero_iff.mp (right_ne_zero_of_mul hσ) (σ.symm i) (mem_univ _)
    simpa [Matrix.one_apply, Function.comp] using ht
  · rintro ⟨hinj, σ, he⟩ h
    have hm : ((1 : Matrix (Fin n) (Fin n) ℤ).submatrix s t).submatrix id σ = 1 := by
      ext i j
      have ht : t (σ j) = s j := (congrFun he j).symm
      simp [Matrix.one_apply, ht, hinj.eq_iff]
    have hd := congrArg Matrix.det hm
    rw [det_permute', h, mul_zero, det_one] at hd
    exact zero_ne_one hd

private def steps {h : ℕ} (E : Fin h → Finset (Fin n × Fin n))
    (x : Fin h → Fin n → Fin n → ℤ) :=
  (List.ofFn fun d : Fin h => of fun i j : Fin n =>
    if (i,j) ∈ E d then x d i j else (0 : ℤ)).prod

private lemma first {h : ℕ} (E : Fin (h+1) → Finset (Fin n × Fin n))
    (x : Fin (h+1) → Fin n → Fin n → ℤ) :
    steps E x = (of fun i j => if (i,j) ∈ E 0 then x 0 i j else (0 : ℤ)) *
      steps (fun d : Fin h => E d.succ) (fun d => x d.succ) := by
  rw [steps, List.ofFn_succ, List.prod_cons]
  rfl

private lemma chains (h : ℕ) (E : Fin h → Finset (Fin n × Fin n)) (s t : Fin k → Fin n) :
    (∃ x, ((steps E x).submatrix s t).det ≠ 0) ↔
      ∃ (p : Fin (h+1) → Fin k → Fin n) (σ : Equiv.Perm (Fin k)),
        p 0 = s ∧ p (Fin.last h) = t ∘ σ ∧
        (∀ d, Function.Injective (p d)) ∧
        ∀ d : Fin h, ∀ i, (p d.castSucc i, p d.succ i) ∈ E d := by
  classical
  induction h generalizing s with
  | zero =>
    constructor
    · rintro ⟨x, hx⟩
      have hn : ((1 : Matrix (Fin n) (Fin n) ℤ).submatrix s t).det ≠ 0 := by
        simpa [steps] using hx
      obtain ⟨hi, σ, he⟩ := (base s t).mp hn
      exact ⟨fun _ => s, σ, rfl, he, fun _ => hi, fun d => Fin.elim0 d⟩
    · rintro ⟨p, σ, rfl, he, hi, _⟩
      refine ⟨0, ?_⟩
      simpa [steps] using (base (p 0) t).mpr ⟨hi 0, σ, he⟩
  | succ h ih =>
    let E' := fun d : Fin h => E d.succ
    constructor
    · rintro ⟨x, hx⟩
      have hi := rows_inj _ _ _ hx
      rw [first] at hx
      obtain ⟨q, hq, he⟩ := extract _ _ _ _ hx
      obtain ⟨p, σ, hp, ht, hinj, hstep⟩ := (ih E' q).mp ⟨_, hq⟩
      refine ⟨Fin.cons s p, σ, rfl, ?_, ?_, ?_⟩
      · rw [← Fin.succ_last, Fin.cons_succ, ht]
      · intro d
        cases d using Fin.cases with
        | zero => exact hi
        | succ d => simpa only [Fin.cons_succ] using hinj d
      · intro d i
        cases d using Fin.cases with
        | zero =>
          simp only [Fin.castSucc_zero, Fin.cons_zero, Fin.cons_succ, hp]
          by_contra hno
          exact he i (by simp [hno])
        | succ d =>
          rw [← Fin.succ_castSucc, Fin.cons_succ, Fin.cons_succ]
          exact hstep d i
    · rintro ⟨p, σ, rfl, ht, hinj, hstep⟩
      let q := fun d : Fin (h+1) => p d.succ
      have tail : ∀ d : Fin h, ∀ i, (q d.castSucc i, q d.succ i) ∈ E' d :=
        fun d i => hstep d.succ i
      obtain ⟨y, hy⟩ := (ih E' (q 0)).mpr ⟨q, σ, rfl, ht, fun d => hinj _, tail⟩
      let a := fun r c : Fin n => if ∃ i, p 0 i = r ∧ q 0 i = c then (1 : ℤ) else 0
      let x : Fin (h+1) → Fin n → Fin n → ℤ := Fin.cons a y
      refine ⟨x, ?_⟩
      have row (i : Fin k) (c : Fin n) :
          (if (p 0 i,c) ∈ E 0 then x 0 (p 0 i) c else 0) =
            if q 0 i = c then 1 else 0 := by
        by_cases hc : q 0 i = c
        · subst c
          have he : (p 0 i, q 0 i) ∈ E 0 := hstep 0 i
          simp [he, x, a, (hinj 0).eq_iff]
        · simp [x, a, (hinj 0).eq_iff, hc]
      have hm : (steps E x).submatrix (p 0) t = (steps E' y).submatrix (q 0) t := by
        rw [first]
        ext i j
        simp only [submatrix_apply, Matrix.mul_apply, of_apply, row, x, Fin.cons_succ,
          ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, mem_univ, ite_true]
        rfl
      rw [hm]
      exact hy

end Hpz80aTransfer

theorem Conjectures.Goldbach.Hpz80aTransfer : (by
  classical
  exact
    ∀ (n h k : ℕ) (E : Fin h → Finset (Fin n × Fin n)) (t : Fin k → Fin n),
      let M := fun x : Fin h → Fin n → Fin n → ℤ =>
        (List.ofFn fun d : Fin h => Matrix.of fun i j : Fin n =>
          if (i,j) ∈ E d then x d i j else (0 : ℤ)).prod
      ∀ s : Fin k → Fin n,
        ((∃ x, ((M x).submatrix s t).det ≠ 0) ↔
        ∃ (p : Fin (h+1) → Fin k → Fin n) (σ : Equiv.Perm (Fin k)),
          p 0 = s ∧ p (Fin.last h) = t ∘ σ ∧
          (∀ d, Function.Injective (p d)) ∧
          ∀ d : Fin h, ∀ i, (p d.castSucc i, p d.succ i) ∈ E d)) := by
  classical
  intro n h k E t M s
  exact Hpz80aTransfer.chains h E s t
