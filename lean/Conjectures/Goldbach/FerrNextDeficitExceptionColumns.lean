import Mathlib

namespace Conjectures.Goldbach.FerrNextDeficitExceptionColumnsAux

private lemma exp_sum_N {N : ℕ} (hN : 1 ≤ N) {d : ℤ} (hd : |d| < (N : ℤ)) :
    (∑ k ∈ Finset.range N,
      Complex.exp (((2 * Real.pi * ((d : ℝ) * (k : ℝ) / (N : ℝ)) : ℝ) : ℂ) * Complex.I)) =
    if d = 0 then (N : ℂ) else 0 := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN_ne : (N : ℝ) ≠ 0 := ne_of_gt hN_pos
  by_cases hd0 : d = 0
  · subst hd0; simp
  · rw [if_neg hd0]
    set r : ℂ := Complex.exp (((2 * Real.pi * ((d : ℝ) / (N : ℝ)) : ℝ) : ℂ) * Complex.I)
    have hpow : ∀ k : ℕ,
        Complex.exp (((2 * Real.pi * ((d : ℝ) * (k : ℝ) / (N : ℝ)) : ℝ) : ℂ) * Complex.I) = r ^ k := by
      intro k; dsimp only [r]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
    simp_rw [hpow]
    have hr_ne : r ≠ 1 := by
      intro hr1
      dsimp only [r] at hr1
      rw [Complex.exp_eq_one_iff] at hr1
      obtain ⟨q, hq⟩ := hr1
      have hpi_ne : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
      have hq' : (((d : ℝ) / (N : ℝ) : ℝ) : ℂ) * (2 * Real.pi * Complex.I) =
          (q : ℂ) * (2 * Real.pi * Complex.I) := by
        calc
          (((d : ℝ) / (N : ℝ) : ℝ) : ℂ) * (2 * Real.pi * Complex.I) =
              (((2 * Real.pi * ((d : ℝ) / (N : ℝ)) : ℝ) : ℂ) * Complex.I) := by push_cast; ring
          _ = (q : ℂ) * (2 * Real.pi * Complex.I) := hq
      have hdiv : (d : ℝ) / (N : ℝ) = (q : ℝ) :=
        Complex.ofReal_injective (by simpa using mul_right_cancel₀ hpi_ne hq')
      have hmul : (d : ℤ) = q * (N : ℤ) := by
        have hR : ((d : ℤ) : ℝ) = ((q * (N : ℤ) : ℤ) : ℝ) := by
          have := congrArg (· * (N : ℝ)) hdiv
          rw [div_mul_cancel₀ _ hN_ne] at this
          simpa [Int.cast_mul] using this
        exact Int.cast_injective hR
      rcases lt_trichotomy q 0 with hqn | rfl | hqp
      · have : q ≤ -1 := by omega
        have : d ≤ -(N : ℤ) := by nlinarith
        have := (abs_lt.mp hd).1; omega
      · simp at hmul; exact hd0 hmul
      · have : 1 ≤ q := by omega
        have : (N : ℤ) ≤ d := by nlinarith
        have := (abs_lt.mp hd).2; omega
    rw [geom_sum_eq hr_ne]
    have hrN : r ^ N = 1 := by
      dsimp only [r]; rw [← Complex.exp_nat_mul]
      have hNC : (N : ℂ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
      have harg : (N : ℂ) * (((2 * Real.pi * ((d : ℝ) / (N : ℝ)) : ℝ) : ℂ) * Complex.I) =
          (d : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; field_simp [hNC]
      rw [harg, Complex.exp_int_mul_two_pi_mul_I]
    rw [hrN, sub_self, zero_div]

private lemma cos_sum_N {N : ℕ} (hN : 1 ≤ N) {d : ℤ} (hd : |d| < (N : ℤ)) :
    (∑ k ∈ Finset.range N, Real.cos (2 * Real.pi * ((d : ℝ) * (k : ℝ) / (N : ℝ)))) =
    if d = 0 then (N : ℝ) else 0 := by
  have h := congrArg Complex.re (exp_sum_N hN hd)
  rw [Complex.re_sum] at h
  have hre : ∀ k : ℕ,
      (Complex.exp (((2 * Real.pi * ((d : ℝ) * (k : ℝ) / (N : ℝ)) : ℝ) : ℂ) * Complex.I)).re =
      Real.cos (2 * Real.pi * ((d : ℝ) * (k : ℝ) / (N : ℝ))) := fun k => by
    rw [Complex.exp_ofReal_mul_I_re]
  simp_rw [hre] at h
  rw [h]
  split_ifs <;> simp

private lemma sin_orth {N : ℕ} (hN : 8 ≤ N) {x y : ℕ}
    (hx : x ∈ Finset.Ico 1 (N / 2)) (hy : y ∈ Finset.Ico 1 (N / 2)) :
    (2 / (N : ℝ)) * (∑ k ∈ Finset.range N,
      Real.sin (2 * Real.pi * (k : ℝ) * (x : ℝ) / (N : ℝ)) *
      Real.sin (2 * Real.pi * (k : ℝ) * (y : ℝ) / (N : ℝ))) =
    if x = y then 1 else 0 := by
  rw [Finset.mem_Ico] at hx hy
  have hprod : ∀ k : ℕ,
      Real.sin (2 * Real.pi * (k : ℝ) * (x : ℝ) / (N : ℝ)) *
      Real.sin (2 * Real.pi * (k : ℝ) * (y : ℝ) / (N : ℝ)) =
      (Real.cos (2 * Real.pi * ((((x : ℤ) - (y : ℤ)) : ℝ) * (k : ℝ) / (N : ℝ))) -
       Real.cos (2 * Real.pi * ((((x : ℤ) + (y : ℤ)) : ℝ) * (k : ℝ) / (N : ℝ)))) / 2 := by
    intro k
    have h1 := Real.cos_sub (2 * Real.pi * (k : ℝ) * (x : ℝ) / (N : ℝ))
      (2 * Real.pi * (k : ℝ) * (y : ℝ) / (N : ℝ))
    have h2 := Real.cos_add (2 * Real.pi * (k : ℝ) * (x : ℝ) / (N : ℝ))
      (2 * Real.pi * (k : ℝ) * (y : ℝ) / (N : ℝ))
    have ha : 2 * Real.pi * (k : ℝ) * (x : ℝ) / (N : ℝ) - 2 * Real.pi * (k : ℝ) * (y : ℝ) / (N : ℝ) =
        2 * Real.pi * ((((x : ℤ) - (y : ℤ)) : ℝ) * (k : ℝ) / (N : ℝ)) := by push_cast; ring
    have hb : 2 * Real.pi * (k : ℝ) * (x : ℝ) / (N : ℝ) + 2 * Real.pi * (k : ℝ) * (y : ℝ) / (N : ℝ) =
        2 * Real.pi * ((((x : ℤ) + (y : ℤ)) : ℝ) * (k : ℝ) / (N : ℝ)) := by push_cast; ring
    rw [ha] at h1; rw [hb] at h2
    linarith
  simp_rw [hprod]
  rw [← Finset.sum_div, Finset.sum_sub_distrib]
  have hd1 : |(x : ℤ) - (y : ℤ)| < (N : ℤ) := by rw [abs_lt]; omega
  have hd2 : |(x : ℤ) + (y : ℤ)| < (N : ℤ) := by rw [abs_lt]; omega
  have hne2 : (x : ℤ) + (y : ℤ) ≠ 0 := by omega
  have h1 := cos_sum_N (by omega : 1 ≤ N) hd1
  have h2 := cos_sum_N (by omega : 1 ≤ N) hd2
  push_cast at h1 h2 ⊢
  rw [h1, h2, if_neg hne2, sub_zero]
  have hN_ne : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  by_cases hxy : x = y
  · subst hxy
    simp only [sub_self, ↓reduceIte]
    field_simp [hN_ne]
  · have hne1 : (x : ℤ) - (y : ℤ) ≠ 0 := by omega
    rw [if_neg hne1, if_neg hxy]
    ring

private lemma sine_parseval {N : ℕ} (hN : 8 ≤ N) (u : ℕ → ℝ)
    (hH : (Finset.Ico 1 (N / 2)).filter (fun x => x.Prime ∧ (N - x).Prime) = ∅) :
    let X := Finset.Ico 1 (N / 2)
    let K := Finset.range N
    let P := fun x : ℕ => if x.Prime then (1 : ℝ) else 0
    let M := fun x : ℕ => P x + P (N - x)
    let S := fun (f : ℕ → ℝ) (k : ℕ) => ∑ x ∈ X, f x * (P x - P (N - x)) * Real.sin (2 * Real.pi * (k : ℝ) * (x : ℝ) / (N : ℝ))
    (2 / (N : ℝ)) * (∑ k ∈ K, S u k ^ 2) = ∑ x ∈ X, u x ^ 2 * M x := by
  intro X K P M S
  have hexp : (2 / (N : ℝ)) * (∑ k ∈ K, S u k ^ 2) =
      ∑ x ∈ X, ∑ y ∈ X, (u x * (P x - P (N - x)) * (u y * (P y - P (N - y)))) *
        ((2 / (N : ℝ)) * ∑ k ∈ K,
          Real.sin (2 * Real.pi * (k : ℝ) * (x : ℝ) / (N : ℝ)) *
          Real.sin (2 * Real.pi * (k : ℝ) * (y : ℝ) / (N : ℝ))) := by
    have hsq : ∀ k ∈ K, S u k ^ 2 =
        ∑ x ∈ X, ∑ y ∈ X, (u x * (P x - P (N - x)) * (u y * (P y - P (N - y)))) *
          (Real.sin (2 * Real.pi * (k : ℝ) * (x : ℝ) / (N : ℝ)) *
           Real.sin (2 * Real.pi * (k : ℝ) * (y : ℝ) / (N : ℝ))) := by
      intro k _; dsimp only [S]; rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => ?_; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => by ring
    rw [Finset.sum_congr rfl hsq, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.mul_sum]
    conv_rhs => rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by ring
  rw [hexp]
  refine Finset.sum_congr rfl fun x hx => ?_
  have hinner : ∀ y ∈ X,
      (u x * (P x - P (N - x)) * (u y * (P y - P (N - y)))) *
        ((2 / (N : ℝ)) * ∑ k ∈ K,
          Real.sin (2 * Real.pi * (k : ℝ) * (x : ℝ) / (N : ℝ)) *
          Real.sin (2 * Real.pi * (k : ℝ) * (y : ℝ) / (N : ℝ))) =
      if y = x then u x ^ 2 * (P x - P (N - x)) ^ 2 else 0 := by
    intro y hy
    rw [sin_orth hN hx hy]
    by_cases hxy : x = y
    · subst hxy; simp; ring
    · have hyx : y ≠ x := Ne.symm hxy; simp [hxy, hyx]
  rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq' X x, if_pos hx]
  have hnotboth : ¬ (x.Prime ∧ (N - x).Prime) := by
    intro hboth
    have hmem : x ∈ (Finset.Ico 1 (N / 2)).filter (fun x => x.Prime ∧ (N - x).Prime) :=
      Finset.mem_filter.mpr ⟨hx, hboth⟩
    rw [hH] at hmem; exact Finset.notMem_empty x hmem
  have hPM : (P x - P (N - x)) ^ 2 = M x := by
    dsimp only [M, P]
    by_cases hp1 : x.Prime <;> by_cases hp2 : (N - x).Prime
    · exact (hnotboth ⟨hp1, hp2⟩).elim
    · simp [hp1, hp2]
    · simp [hp1, hp2]
    · simp [hp1, hp2]
  rw [hPM]

end Conjectures.Goldbach.FerrNextDeficitExceptionColumnsAux

open Conjectures.Goldbach.FerrNextDeficitExceptionColumnsAux

theorem Conjectures.Goldbach.FerrNextDeficitExceptionColumns : (by
  classical
  exact ∀ N : ℕ, 8 ≤ N → Even N →
    let X := Finset.Ico 1 (N / 2)
    let K := Finset.range N
    let P := fun x : ℕ => if x.Prime then (1 : ℝ) else 0
    let M := fun x : ℕ => P x + P (N-x)
    let H := X.filter (fun x => x.Prime ∧ (N-x).Prime)
    let S := fun (u : ℕ → ℝ) (k : ℕ) => ∑ x ∈ X, u x * (P x - P (N-x)) * Real.sin (2 * Real.pi * (k:ℝ) * (x:ℝ) / (N:ℝ))
    let D := fun (u v : ℕ → ℝ) => (∑ x ∈ X, u x * v x * M x) - 2 / (N:ℝ) * ∑ k ∈ K, S u k * S v k
    ∀ (m r : ℕ) (u : Fin m → ℕ → ℝ) (a : Fin m → Fin r → ℝ) (b : Fin r → ℕ → ℝ),
    let R := fun (i : Fin m) (k : ℕ) => S (u i) k - ∑ j, a i j * b j k
    ∀ B : Finset ℕ, B ⊆ K → H = ∅ →
    (∀ i j, (∑ x ∈ X, u i x * u j x * M x) = if i = j then 1 else 0) →
    (∀ i, ∀ k ∈ K \ B, R i k = 0) → m ≤ r + B.card) := by
  classical
  intro N hN _ X K P M H S _D m r u a b R B _hBK hH horth hzero
  let Φ : (Fin m → ℝ) →ₗ[ℝ] ((Fin r → ℝ) × (↥B → ℝ)) :=
    { toFun := fun c => (fun j => ∑ i : Fin m, c i * a i j, fun k => ∑ i : Fin m, c i * R i k.val)
      map_add' := fun x y => by
        ext j
        · simp [add_mul, Finset.sum_add_distrib]
        · simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun s x => by
        ext j
        · simp [mul_assoc, Finset.mul_sum]
        · simp [mul_assoc, Finset.mul_sum] }
  have hinj : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    have hca : ∀ j : Fin r, (∑ i : Fin m, c i * a i j) = 0 := fun j =>
      congrFun (congrArg Prod.fst hc) j
    have hcR : ∀ k ∈ B, (∑ i : Fin m, c i * R i k) = 0 := fun k hk =>
      congrFun (congrArg Prod.snd hc) ⟨k, hk⟩
    have hSU : ∀ k ∈ K, S (fun x => ∑ i : Fin m, c i * u i x) k = 0 := by
      intro k hk
      have hlin : S (fun x => ∑ i : Fin m, c i * u i x) k =
          (∑ i : Fin m, c i * R i k) + ∑ j : Fin r, (∑ i : Fin m, c i * a i j) * b j k := by
        have h1 : (∑ i : Fin m, c i * S (u i) k) = S (fun x => ∑ i : Fin m, c i * u i x) k := by
          dsimp only [S]
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => by ring
        have h2 : (∑ i : Fin m, c i * ∑ j : Fin r, a i j * b j k) =
            ∑ j : Fin r, (∑ i : Fin m, c i * a i j) * b j k := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => by ring
        have h3 : (∑ i : Fin m, c i * R i k) =
            (∑ i : Fin m, c i * S (u i) k) - ∑ i : Fin m, c i * ∑ j : Fin r, a i j * b j k := by
          dsimp only [R]
          simp_rw [mul_sub]
          rw [Finset.sum_sub_distrib]
        linarith
      rw [hlin]
      have h2 : (∑ j : Fin r, (∑ i : Fin m, c i * a i j) * b j k) = 0 :=
        Finset.sum_eq_zero fun j _ => by rw [hca j, zero_mul]
      have h1 : (∑ i : Fin m, c i * R i k) = 0 := by
        by_cases hkB : k ∈ B
        · exact hcR k hkB
        · exact Finset.sum_eq_zero fun i _ => by rw [hzero i k (Finset.mem_sdiff.mpr ⟨hk, hkB⟩), mul_zero]
      rw [h1, h2, add_zero]
    have hpars := sine_parseval hN (fun x => ∑ i : Fin m, c i * u i x) hH
    have hsum0 : (∑ x ∈ X, (∑ i : Fin m, c i * u i x) ^ 2 * M x) = 0 := by
      rw [← hpars]
      have : (∑ k ∈ K, S (fun x => ∑ i : Fin m, c i * u i x) k ^ 2) = 0 :=
        Finset.sum_eq_zero fun k hk => by rw [hSU k hk]; ring
      rw [this, mul_zero]
    have hcsq : (∑ x ∈ X, (∑ i : Fin m, c i * u i x) ^ 2 * M x) = ∑ i : Fin m, c i ^ 2 := by
      have hexp : ∀ x ∈ X, (∑ i : Fin m, c i * u i x) ^ 2 * M x =
          ∑ i : Fin m, ∑ j : Fin m, (c i * c j) * (u i x * u j x * M x) := by
        intro x _
        rw [sq, Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [Finset.sum_congr rfl hexp, Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      have hinner : ∀ j : Fin m,
          (∑ x ∈ X, (c i * c j) * (u i x * u j x * M x)) = if j = i then c i ^ 2 else 0 := by
        intro j
        rw [← Finset.mul_sum, horth i j]
        by_cases hij : i = j
        · subst hij; simp [sq]
        · have hji : j ≠ i := Ne.symm hij; simp [hij, hji]
      simp_rw [hinner]
      rw [Finset.sum_ite_eq' Finset.univ i, if_pos (Finset.mem_univ i)]
    rw [hcsq] at hsum0
    funext i
    have hi0 : c i ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (c j))).mp hsum0 i (Finset.mem_univ i)
    exact sq_eq_zero_iff.mp hi0
  have hle := LinearMap.finrank_le_finrank_of_injective hinj
  simp only [Module.finrank_prod, Module.finrank_fintype_fun_eq_card,
    Fintype.card_fin, Fintype.card_coe] at hle
  exact hle
