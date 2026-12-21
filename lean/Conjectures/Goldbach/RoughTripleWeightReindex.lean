import Mathlib

private theorem roughHead {n p : ℕ} {l : List ℕ} (e : n.primeFactorsList = p :: l) :
    n.minFac = p ∧ (n / n.minFac).primeFactorsList = l := by
  have h := (Nat.primeFactorsList_ne_nil n).mp (by rw [e]; simp)
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (show 2 ≤ n by omega)
  rw [Nat.add_comm] at hk
  subst n
  rw [Nat.primeFactorsList_add_two, List.cons.injEq] at e
  exact e


theorem Conjectures.Goldbach.RoughTripleWeightReindex : (by
  classical
  exact ∀ (N : ℕ) (f : ℕ → ℕ → ℕ → ℝ),
    let P := (Finset.Icc 2 N).filter Nat.Prime
    let B := (P.product (P.product P)).filter (fun i =>
      i.1 < i.2.1 ∧ i.2.1 < i.2.2 ∧ i.1 * i.2.1 * i.2.2 < N)
    let T := (Finset.Ico 2 N).filter (fun n =>
      ArithmeticFunction.cardFactors n = 3 ∧ Squarefree n)
    (∑ i ∈ B, f (i.1 * i.2.1 * i.2.2) i.1 i.2.1) =
      ∑ n ∈ T, f n n.minFac (n / n.minFac).minFac) := by

  classical
  intro N f P B T
  have factors (i : ℕ × ℕ × ℕ) (hi : i ∈ B) :
      (i.1 * i.2.1 * i.2.2).primeFactorsList = [i.1, i.2.1, i.2.2] := by
    rcases i with ⟨p,q,r⟩
    obtain ⟨hi,hpq,hqr,_⟩ := Finset.mem_filter.mp hi
    obtain ⟨hp,hqr'⟩ := Finset.mem_product.mp hi
    obtain ⟨hq,hr⟩ := Finset.mem_product.mp hqr'
    have hp : p.Prime := (Finset.mem_filter.mp hp).2
    have hq : q.Prime := (Finset.mem_filter.mp hq).2
    have hr : r.Prime := (Finset.mem_filter.mp hr).2
    symm
    refine List.Perm.eq_of_pairwise' (r := (· ≤ ·)) ?_ (Nat.primeFactorsList_sorted _).pairwise ?_
    · simp [hpq.le,hqr.le,(hpq.trans hqr).le]
    · exact Nat.primeFactorsList_unique (by simp [mul_assoc]) (by simp [hp,hq,hr])
  refine Finset.sum_bij (fun i _ => i.1 * i.2.1 * i.2.2) ?_ ?_ ?_ ?_
  · intro i hi
    have e := factors i hi
    have h2 := (Nat.primeFactorsList_ne_nil (i.1 * i.2.1 * i.2.2)).mp (by rw [e]; simp)
    obtain ⟨_,hpq,hqr,hN⟩ := Finset.mem_filter.mp hi
    refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨h2,hN⟩, ?_, ?_⟩
    · rw [ArithmeticFunction.cardFactors_apply, e]; rfl
    · rw [Nat.squarefree_iff_nodup_primeFactorsList (by omega), e]
      simp [hpq.ne,hqr.ne,(hpq.trans hqr).ne]
  · intro i hi j hj eq
    have e := factors i hi
    rw [eq, factors j hj] at e
    simp only [List.cons.injEq] at e
    exact Prod.ext e.1.symm (Prod.ext e.2.1.symm e.2.2.1.symm)
  · intro n hn
    obtain ⟨hn',hc,hs⟩ := Finset.mem_filter.mp hn
    obtain ⟨h2,hN⟩ := Finset.mem_Ico.mp hn'
    rw [ArithmeticFunction.cardFactors_apply] at hc
    obtain ⟨p,q,r,e⟩ := List.length_eq_three.mp hc
    have hp : ∀ t ∈ n.primeFactorsList, t ∈ P := by
      intro t ht
      have h := Nat.prime_of_mem_primeFactorsList ht
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
        ⟨h.two_le,(Nat.le_of_mem_primeFactorsList ht).trans hN.le⟩,h⟩
    have hsort := (Nat.primeFactorsList_sorted n).pairwise
    have hd := hs.nodup_primeFactorsList
    have prod := Nat.prod_primeFactorsList (show n ≠ 0 by omega)
    rw [e] at hp hsort hd prod
    simp at hp hsort hd prod
    refine ⟨(p,q,r), ?_, ?_⟩
    · refine Finset.mem_filter.mpr ⟨Finset.mk_mem_product hp.1
        (Finset.mk_mem_product hp.2.1 hp.2.2), ?_, ?_, ?_⟩
      · exact lt_of_le_of_ne hsort.1.1 hd.1.1
      · exact lt_of_le_of_ne hsort.2 hd.2
      · change p * q * r < N
        rwa [mul_assoc,prod]
    · simpa [mul_assoc] using prod
  · intro i hi
    obtain ⟨hp,hs⟩ := roughHead (factors i hi)
    have hq := (roughHead hs).1
    rw [hq,hp]
