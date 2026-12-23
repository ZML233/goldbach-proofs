import Mathlib
import Conjectures.Goldbach.ZpFactorGap

open Finset Polynomial

private lemma prony_roots (S : Finset ℝ) (d : ℕ) :
    (∃ c : ℕ → ℝ, ∀ t ∈ S, t^d = ∑ i ∈ range d, c i * t^i) ↔ S.card ≤ d := by
  classical
  constructor
  · rintro ⟨c, hc⟩
    let Q : Polynomial ℝ := ∑ i ∈ range d, C (c i) * X^i
    have hQ : Q.degree < d := by
      unfold Q
      rw [← Fin.sum_univ_eq_sum_range]
      exact degree_sum_fin_lt (fun i : Fin d => c i)
    have hp : (X^d - Q).Monic := monic_X_pow_sub hQ
    have hd : (X^d - Q).natDegree = d := by
      apply natDegree_eq_of_degree_eq_some
      rw [degree_sub_eq_left_of_degree_lt (by rwa [degree_X_pow]), degree_X_pow]
    refine (card_le_degree_of_subset_roots (p := X^d - Q) ?_).trans hd.le
    intro t ht
    apply (mem_roots hp.ne_zero).mpr
    simp only [IsRoot, Q, eval_sub, eval_pow, eval_X, eval_finsetSum, eval_mul, eval_C,
      hc t ht, sub_self]
  · intro hs
    let Q : Polynomial ℝ := ∏ t ∈ S, (X - C t)
    let P := X^(d - S.card) * Q
    have hQ : Q.Monic := monic_prod_X_sub_C id S
    have hX : (X^(d - S.card) : Polynomial ℝ).Monic := monic_X_pow _
    have hP : P.Monic := hX.mul hQ
    have hd : P.natDegree = d := by
      have hdeg : Q.natDegree = S.card := natDegree_finsetProd_X_sub_C_eq_card S id
      unfold P
      rw [hX.natDegree_mul hQ, natDegree_X_pow, hdeg]
      omega
    have hlead : P.coeff d = 1 := by rw [← hd, coeff_natDegree, hP.leadingCoeff]
    refine ⟨fun i => -P.coeff i, ?_⟩
    intro t ht
    have hzero : P.eval t = 0 := by
      have hroot : Q.eval t = 0 := by
        simp only [Q, eval_prod, eval_sub, eval_X, eval_C]
        exact prod_eq_zero ht (sub_self t)
      simp [P, hroot]
    rw [eval_eq_sum_range, hd, sum_range_succ, hlead, one_mul] at hzero
    simp only [neg_mul, sum_neg_distrib]
    linarith

private lemma prony_linear {A : Finset ℕ} (x : ℕ → ℝ) (d : ℕ) (c : ℕ → ℝ) :
    let D := fun k : ℕ => ∑ m ∈ A, (1-2*x m)*(x m)^k
    (∀ k : ℕ, D (k+d) = ∑ i ∈ range d, c i * D (k+i)) ↔
      ∀ m ∈ A, x m ≠ 1/2 → (x m)^d = ∑ i ∈ range d, c i * (x m)^i := by
  classical
  intro D
  let f := fun m => (1-2*x m) * ((x m)^d - ∑ i ∈ range d, c i * (x m)^i)
  have he (k : ℕ) : D (k+d) - (∑ i ∈ range d, c i * D (k+i)) =
      ∑ m ∈ A, f m * (x m)^k := by
    unfold D
    simp only [mul_sum]
    rw [sum_comm (s := range d), ← sum_sub_distrib]
    refine sum_congr rfl fun m _ => ?_
    simp only [f, mul_sub, sub_mul, mul_sum, sum_mul, pow_add]
    congr 1
    · ring
    · refine sum_congr rfl fun i _ => ?_
      ring
  have heq (k : ℕ) : D (k+d) = (∑ i ∈ range d, c i * D (k+i)) ↔
      ∑ m ∈ A, f m * (x m)^k = 0 := by rw [← sub_eq_zero, he]
  simp_rw [heq]
  constructor
  · intro h
    have hz (k : ℕ) : ∑ m ∈ A, f m * ((1-2*x m)*(x m)^k) = 0 := by
      have heq : (∑ m ∈ A, f m * ((1-2*x m)*(x m)^k)) =
          (∑ m ∈ A, f m * (x m)^k) - 2 * ∑ m ∈ A, f m * (x m)^(k+1) := by
        rw [mul_sum, ← sum_sub_distrib]
        exact sum_congr rfl fun m _ => by ring
      rw [heq, h, h]
      ring
    have hs : ∑ m ∈ A, (f m)^2 = 0 := by
      calc
        _ = (∑ m ∈ A, f m * ((1-2*x m)*(x m)^d)) -
            ∑ i ∈ range d, c i * ∑ m ∈ A, f m * ((1-2*x m)*(x m)^i) := by
          simp only [mul_sum]
          rw [sum_comm (s := range d), ← sum_sub_distrib]
          refine sum_congr rfl fun m _ => ?_
          rw [sq]
          conv_lhs => rhs; unfold f
          simp only [mul_sub, mul_sum]
          congr 1
          refine sum_congr rfl fun i _ => ?_
          ring
        _ = 0 := by simp [hz]
    intro m hm hm'
    have hfm := (sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (f i))).mp hs m hm
    have hn : 1 - 2 * x m ≠ 0 := by intro h'; apply hm'; linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp (sq_eq_zero_iff.mp hfm)).resolve_left hn)
  · intro h k
    refine sum_eq_zero fun m hm => ?_
    by_cases hm' : x m = 1/2
    · norm_num [f, hm']
    · simp only [f, h m hm hm', sub_self, mul_zero, zero_mul]

theorem Conjectures.Goldbach.ExplorepASignedProny : (by
  classical
  exact
    ∀ N : ℕ, 8 ≤ N → Even N →
    let A := (Finset.range N).filter (fun m => N ≤ 4*m ∧ 4*m ≤ 3*N ∧ m.Coprime N ∧ (N-m).Prime ∧ (m.Prime ∨ ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ m = a*b))
    let x := fun m : ℕ => Real.log (m.minFac : ℝ) / Real.log (m : ℝ)
    let B := A.filter (fun m => m.Prime)
    let R := ((A.filter (fun m => ¬ m.Prime)).image x).erase (1/2)
    let D := fun k : ℕ => ∑ m ∈ A, (1-2*x m)*(x m)^k
    ∀ d : ℕ, Iff (∃ c : ℕ → ℝ, ∀ k : ℕ, D (k+d) = ∑ i ∈ Finset.range d, c i * D (k+i)) (R.card + (if B.Nonempty then 1 else 0) ≤ d)) := by
  classical
  intro N hN _ A x B R D d
  let S := (A.image x).erase (1/2)
  have htwo (m : ℕ) (hm : m ∈ A) : 2 ≤ m := by
    have h := (mem_filter.mp hm).2.1
    omega
  have hp (m : ℕ) (hm : m ∈ A) (hmp : m.Prime) : x m = 1 :=
    (Conjectures.Goldbach.ZpFactorGap m (htwo m hm)).1 hmp
  have hnot : (1 : ℝ) ∉ R := by
    intro hr
    obtain ⟨m, hm, he⟩ := mem_image.mp (mem_erase.mp hr).2
    obtain ⟨hma, hmp⟩ := mem_filter.mp hm
    have hh : x m ≤ 1/2 := ((Conjectures.Goldbach.ZpFactorGap m (htwo m hma)).2 hmp).2.1
    linarith
  have hsub : R ⊆ S := by
    intro t ht
    obtain ⟨hne, hm⟩ := mem_erase.mp ht
    obtain ⟨m, ha, rfl⟩ := mem_image.mp hm
    exact mem_erase.mpr ⟨hne, mem_image_of_mem x (mem_filter.mp ha).1⟩
  have hmem (t : ℝ) (ht : t ∈ S) : (t = 1 ∧ B.Nonempty) ∨ t ∈ R := by
    obtain ⟨hne, him⟩ := mem_erase.mp ht
    obtain ⟨m, hm, rfl⟩ := mem_image.mp him
    by_cases hmp : m.Prime
    · exact Or.inl ⟨hp m hm hmp, m, mem_filter.mpr ⟨hm, hmp⟩⟩
    · exact Or.inr (mem_erase.mpr ⟨hne, mem_image_of_mem x (mem_filter.mpr ⟨hm, hmp⟩)⟩)
  have hcard : S.card = R.card + (if B.Nonempty then 1 else 0) := by
    split
    · rename_i hb
      obtain ⟨m, hm⟩ := hb
      obtain ⟨hma, hmp⟩ := mem_filter.mp hm
      have h1 : (1 : ℝ) ∈ S := mem_erase.mpr ⟨by norm_num,
        mem_image.mpr ⟨m, hma, hp m hma hmp⟩⟩
      have heq : S = insert 1 R := by
        apply Subset.antisymm _ (insert_subset h1 hsub)
        intro t ht
        exact mem_insert.mpr ((hmem t ht).imp_left And.left)
      rw [heq, card_insert_of_notMem hnot]
    · rename_i hb
      have heq : S = R := by
        apply Subset.antisymm _ hsub
        intro t ht
        exact (hmem t ht).resolve_left (fun h => hb h.2)
      rw [heq, add_zero]
  rw [← hcard, ← prony_roots]
  apply exists_congr
  intro c
  refine (prony_linear (A := A) x d c).trans ?_
  constructor
  · intro h t ht
    obtain ⟨hne, him⟩ := mem_erase.mp ht
    obtain ⟨m, hm, rfl⟩ := mem_image.mp him
    exact h m hm hne
  · intro h m hm hne
    exact h (x m) (mem_erase.mpr ⟨hne, mem_image_of_mem x hm⟩)
