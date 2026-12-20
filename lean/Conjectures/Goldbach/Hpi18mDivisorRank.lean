import Mathlib

open Finset Polynomial
set_option maxHeartbeats 1200000 in
theorem Conjectures.Goldbach.Hpi18mDivisorRank : (by
  classical
  exact
    ∀ (P : Finset ℕ) (L : ℕ), (∀ p ∈ P, 0 < p) →
    let D := ∑ d ∈ P.biUnion (fun p => Nat.divisors p), Nat.totient d
    let H := fun (f : ℕ → ℕ) (p a : ℕ) =>
      ∑ i ∈ (Finset.range L).filter (fun i => i % p = a), f i
    ((∀ f g : ℕ → ℕ, (∀ p ∈ P, ∀ a < p, H f p a = H g p a) →
      ∀ i < L, f i = g i) ↔ L ≤ D)) := by
  classical
  dsimp only
  intro P L hP
  let S := P.biUnion (fun p => Nat.divisors p)
  let D := ∑ d ∈ S, Nat.totient d
  let H := fun (f : ℕ → ℕ) (p a : ℕ) =>
    ∑ i ∈ (range L).filter (fun i => i % p = a), f i
  let W := fun (n : ℕ) (v : ℕ → ℤ) => ∑ i ∈ range n, C (v i) * X^i
  have coeff (n : ℕ) (v : ℕ → ℤ) (i : ℕ) :
      (W n v).coeff i = if i < n then v i else 0 := by
    simp [W,finsetSum_coeff,coeff_C_mul_X_pow]
  have deg (n : ℕ) (v : ℕ → ℤ) (h : W n v ≠ 0) : (W n v).natDegree < n := by
    by_contra! hn
    have hl := leadingCoeff_ne_zero.mpr h
    apply hl
    rw [leadingCoeff,coeff,ite_eq_right (not_lt.mpr hn)]
  let R := fun (p : ℕ) (v : ℕ → ℤ) a =>
    ∑ i ∈ (range L).filter (fun i => i % p = a), v i
  have rd (p : ℕ) (hp : 0 < p) (v : ℕ → ℤ) :
      (X^p-1 : ℤ[X]) ∣ W L v - W p (R p v) := by
    have eq : W p (R p v) = ∑ i ∈ range L, C (v i) * X^(i % p) := by
      rw [← sum_fiberwise_of_maps_to (g:=fun i => i % p) (t:=range p)
        (fun _ _ => mem_range.mpr (Nat.mod_lt _ hp)) (fun i => C (v i) * X^(i % p))]
      refine sum_congr rfl fun a _ => ?_
      dsimp only [R]
      rw [map_sum,sum_mul]
      refine sum_congr rfl fun i hi => ?_
      rw [(mem_filter.mp hi).2]
    rw [eq]
    unfold W
    rw [← sum_sub_distrib]
    refine dvd_sum fun i _ => ?_
    have e : (X : ℤ[X])^i = X^(i % p) * (X^p)^(i/p) := by
      rw [← pow_mul,← pow_add,Nat.mod_add_div]
    rw [← mul_sub,e,← mul_sub_one]
    apply dvd_mul_of_dvd_right
    apply dvd_mul_of_dvd_right
    simpa using sub_dvd_pow_sub_pow (X^p : ℤ[X]) 1 (i/p)
  have test (p : ℕ) (hp : 0 < p) (v : ℕ → ℤ) :
      (X^p-1 : ℤ[X]) ∣ W L v ↔ ∀ a < p, R p v a = 0 := by
    constructor
    · intro h a ha
      have hd : (X^p-1 : ℤ[X]) ∣ W p (R p v) := by
        simpa only [sub_sub_cancel] using dvd_sub h (rd p hp v)
      have zero : W p (R p v) = 0 := by
        by_contra hn
        have he : (X^p-1 : ℤ[X]).natDegree = p := by
          simpa using (natDegree_X_pow_sub_C (n:=p) (1 : ℤ))
        exact (deg _ _ hn).not_ge (he.ge.trans (natDegree_le_of_dvd hd hn))
      have h0 := coeff p (R p v) a
      rw [zero,coeff_zero,ite_eq_left ha] at h0
      exact h0.symm
    · intro h
      have he : W p (R p v) = 0 := by
        apply sum_eq_zero
        intro a ha
        rw [h a (mem_range.mp ha),map_zero,zero_mul]
      simpa only [he, sub_zero] using rd p hp v
  have diff (p a : ℕ) (f g : ℕ → ℕ) :
      R p (fun i => (f i : ℤ) - g i) a = (H f p a : ℤ) - H g p a := by
    simp only [R,H,sum_sub_distrib,Nat.cast_sum]
  constructor
  · intro uniq
    by_contra! hshort
    change D < L at hshort
    let U := ∏ d ∈ S, cyclotomic d ℤ
    have mon : U.Monic := monic_prod_of_monic _ _ fun i _ => cyclotomic.monic i ℤ
    have degu : U.natDegree = D := by
      unfold U
      rw [natDegree_prod_of_monic _ _ (fun i _ => cyclotomic.monic i ℤ)]
      simp only [D,natDegree_cyclotomic]
    let f := fun i => (U.coeff i).toNat
    let g := fun i => (-U.coeff i).toNat
    let v := fun i => (f i : ℤ) - g i
    have hv (i : ℕ) : v i = U.coeff i := by dsimp only [v,f,g]; omega
    have rep : W L v = U := by
      ext i
      rw [coeff,hv]
      split
      · rfl
      · exact (coeff_eq_zero_of_natDegree_lt (by rw [degu]; exact hshort.trans_le (by omega) : U.natDegree < i)).symm
    have cond (p : ℕ) (hp : p ∈ P) (a : ℕ) (ha : a < p) : H f p a = H g p a := by
      have hd : (X^p-1 : ℤ[X]) ∣ W L v := by
        rw [rep,← prod_cyclotomic_eq_X_pow_sub_one (hP p hp)]
        exact prod_dvd_prod_of_subset _ _ _ (subset_biUnion_of_mem _ hp)
      have hr := (test p (hP p hp) v).mp hd a ha
      unfold v at hr
      rw [diff] at hr
      omega
    have hh : f U.natDegree = g U.natDegree := uniq f g cond _ (degu.trans_lt hshort)
    have hm : U.coeff U.natDegree = 1 := mon
    unfold f g at hh
    omega
  · intro bound f g h i hi
    let v := fun i => (f i : ℤ) - g i
    let F := (W L v).map (Int.castRingHom ℚ)
    have dvd (p : ℕ) (hp : p ∈ P) : (X^p-1 : ℚ[X]) ∣ F := by
      have h0 : (X^p-1 : ℤ[X]) ∣ W L v := by
        apply (test p (hP p hp) v).mpr
        intro a ha
        unfold v
        rw [diff, show H f p a = H g p a from h p hp a ha,sub_self]
      simpa [F] using map_dvd (Polynomial.mapRingHom (Int.castRingHom ℚ)) h0
    have mult : (∏ d ∈ S, cyclotomic d ℚ) ∣ F := by
      apply Finset.prod_dvd_of_coprime
      · exact fun _ _ _ _ he => cyclotomic.isCoprime_rat he
      · intro d hd
        obtain ⟨p,hp,hd⟩ := mem_biUnion.mp hd
        have hdv := dvd p hp
        rw [← prod_cyclotomic_eq_X_pow_sub_one (hP p hp)] at hdv
        exact (dvd_prod_of_mem (fun j => cyclotomic j ℚ) hd).trans hdv
    have hf : F = 0 := by
      by_contra hn
      have ne : W L v ≠ 0 := by intro e; apply hn; simp [F,e]
      have le := natDegree_le_of_dvd mult hn
      rw [natDegree_prod_of_monic _ _ (fun d _ => cyclotomic.monic d ℚ)] at le
      simp only [natDegree_cyclotomic] at le
      have de : F.natDegree < L := natDegree_map_le.trans_lt (deg _ _ ne)
      exact de.not_ge (bound.trans le)
    have e := congrArg (fun p : ℚ[X] => p.coeff i) hf
    simp only [F,coeff_map,Int.coe_castRingHom,coeff,ite_eq_left hi,coeff_zero] at e
    have hz : v i = 0 := by exact_mod_cast e
    unfold v at hz
    omega
