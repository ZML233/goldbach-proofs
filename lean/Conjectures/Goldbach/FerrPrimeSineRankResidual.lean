import Mathlib

namespace Conjectures.Goldbach.FerrPrimeSineRankResidualAux

private lemma sum_cos_two_pi_mul_div_eq_zero (N : ℕ) (hN : 0 < N) (z : ℤ)
    (hndvd : ¬ ((N : ℤ) ∣ z)) :
    ∑ k ∈ Finset.range N, Real.cos (2 * Real.pi * (k : ℝ) * (z : ℝ) / (N : ℝ)) = 0 := by
  let ζ : ℂ := Complex.exp ((2 * Real.pi * (z : ℝ) / (N : ℝ) : ℝ) * Complex.I)
  have hterm : ∀ k : ℕ,
      Real.cos (2 * Real.pi * (k : ℝ) * (z : ℝ) / (N : ℝ)) = (ζ ^ k).re := by
    intro k
    have hpow : ζ ^ k = Complex.exp ((2 * Real.pi * (k : ℝ) * (z : ℝ) / (N : ℝ) : ℝ) * Complex.I) := by
      dsimp [ζ]
      rw [← Complex.exp_nat_mul]
      congr 1
      push_cast
      ring
    rw [hpow, Complex.exp_ofReal_mul_I_re]
  simp_rw [hterm]
  rw [← Complex.re_sum]
  have hζ_ne : ζ ≠ 1 := by
    intro h1
    rw [Complex.exp_eq_one_iff] at h1
    rcases h1 with ⟨q, hq⟩
    have hpi : (2 * Real.pi : ℂ) * Complex.I ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero two_ne_zero ?_) Complex.I_ne_zero
      exact Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
    have hq' : ((z : ℂ) / (N : ℂ)) * (2 * Real.pi * Complex.I) =
        (q : ℂ) * (2 * Real.pi * Complex.I) := by
      convert hq using 1
      push_cast
      ring
    have hzN : (z : ℂ) / (N : ℂ) = (q : ℂ) := mul_right_cancel₀ hpi hq'
    have hzC : (z : ℂ) = (N : ℂ) * (q : ℂ) := by
      rw [div_eq_iff hN_ne] at hzN
      rw [hzN, mul_comm]
    have hzZ : z = (N : ℤ) * q := by
      exact_mod_cast hzC
    exact hndvd ⟨q, hzZ⟩
  have hζN : ζ ^ N = 1 := by
    dsimp [ζ]
    rw [← Complex.exp_nat_mul]
    rw [Complex.exp_eq_one_iff]
    refine ⟨z, ?_⟩
    have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
    push_cast
    field_simp [hN_ne]
  rw [geom_sum_eq hζ_ne, hζN, sub_self, zero_div, Complex.zero_re]

private lemma sum_sin_mul_sin_eq (N : ℕ) (hN : 8 ≤ N) (hNeven : Even N)
    {x y : ℕ} (hx : x ∈ Finset.Ico 1 (N / 2)) (hy : y ∈ Finset.Ico 1 (N / 2)) :
    ∑ k ∈ Finset.range N,
      Real.sin (2 * Real.pi * (k : ℝ) * (x : ℝ) / (N : ℝ)) *
      Real.sin (2 * Real.pi * (k : ℝ) * (y : ℝ) / (N : ℝ)) =
    if x = y then (N : ℝ) / 2 else 0 := by
  have hNpos : 0 < N := by omega
  have hx1 : 1 ≤ x := (Finset.mem_Ico.mp hx).1
  have hx2 : x < N / 2 := (Finset.mem_Ico.mp hx).2
  have hy1 : 1 ≤ y := (Finset.mem_Ico.mp hy).1
  have hy2 : y < N / 2 := (Finset.mem_Ico.mp hy).2
  have hrewrite : ∀ k : ℕ,
      Real.sin (2 * Real.pi * (k : ℝ) * (x : ℝ) / (N : ℝ)) *
      Real.sin (2 * Real.pi * (k : ℝ) * (y : ℝ) / (N : ℝ)) =
      (Real.cos (2 * Real.pi * (k : ℝ) * (((x : ℤ) - (y : ℤ) : ℤ) : ℝ) / (N : ℝ)) -
       Real.cos (2 * Real.pi * (k : ℝ) * (((x : ℤ) + (y : ℤ) : ℤ) : ℝ) / (N : ℝ))) / 2 := by
    intro k
    have hsp : ∀ a b : ℝ, Real.sin a * Real.sin b = (Real.cos (a - b) - Real.cos (a + b)) / 2 := by
      intro a b; rw [Real.cos_sub, Real.cos_add]; ring
    rw [hsp]
    have h1 : 2 * Real.pi * (k : ℝ) * (x : ℝ) / (N : ℝ) -
        2 * Real.pi * (k : ℝ) * (y : ℝ) / (N : ℝ) =
        2 * Real.pi * (k : ℝ) * (((x : ℤ) - (y : ℤ) : ℤ) : ℝ) / (N : ℝ) := by
      push_cast; ring
    have h2 : 2 * Real.pi * (k : ℝ) * (x : ℝ) / (N : ℝ) +
        2 * Real.pi * (k : ℝ) * (y : ℝ) / (N : ℝ) =
        2 * Real.pi * (k : ℝ) * (((x : ℤ) + (y : ℤ) : ℤ) : ℝ) / (N : ℝ) := by
      push_cast; ring
    rw [h1, h2]
  simp_rw [hrewrite, sub_div, Finset.sum_sub_distrib, ← Finset.sum_div]
  have hndvd_add : ¬ ((N : ℤ) ∣ ((x : ℤ) + (y : ℤ))) := by
    rintro ⟨q, hq⟩
    have hpos : (0 : ℤ) < (x : ℤ) + (y : ℤ) := by omega
    have hlt : (x : ℤ) + (y : ℤ) < (N : ℤ) := by omega
    have hq1 : 1 ≤ q := by nlinarith
    nlinarith
  rw [sum_cos_two_pi_mul_div_eq_zero N hNpos ((x : ℤ) + (y : ℤ)) hndvd_add, zero_div, sub_zero]
  split_ifs with hxy
  · subst hxy
    simp [Finset.sum_const, Finset.card_range]
  · have hndvd_sub : ¬ ((N : ℤ) ∣ ((x : ℤ) - (y : ℤ))) := by
      rintro ⟨q, hq⟩
      have hne : (x : ℤ) - (y : ℤ) ≠ 0 := by omega
      have hlt : (x : ℤ) - (y : ℤ) < (N : ℤ) := by omega
      have hgt : -(N : ℤ) < (x : ℤ) - (y : ℤ) := by omega
      have hqne : q ≠ 0 := by
        intro hq0
        rw [hq0, mul_zero] at hq
        exact hne hq
      rcases lt_or_gt_of_ne hqne with hqneg | hqpos
      · have : q ≤ -1 := by omega
        nlinarith
      · have : 1 ≤ q := by omega
        nlinarith
    rw [sum_cos_two_pi_mul_div_eq_zero N hNpos ((x : ℤ) - (y : ℤ)) hndvd_sub, zero_div]

private lemma sum_inner_sq_le_one_of_pairwise_orth {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {m : ℕ} (w : Fin m → E)
    (horth : ∀ i j : Fin m, i ≠ j → inner ℝ (w i) (w j) = 0)
    (hnorm : ∀ i : Fin m, ‖w i‖ ^ 2 ≤ 1) (e : E) (he : ‖e‖ = 1) :
    ∑ i : Fin m, (inner ℝ (w i) e) ^ 2 ≤ 1 := by
  let c : Fin m → ℝ := fun i => inner ℝ (w i) e
  let s : E := ∑ i : Fin m, c i • w i
  have hnonneg : 0 ≤ ‖e - s‖ ^ 2 := sq_nonneg _
  rw [norm_sub_sq_real] at hnonneg
  have hinner_es : inner ℝ e s = ∑ i : Fin m, c i ^ 2 := by
    dsimp [s]
    rw [inner_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_smul_right, real_inner_comm (w i) e]
    dsimp [c]
    ring
  have hnorm_s : ‖s‖ ^ 2 ≤ ∑ i : Fin m, c i ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    dsimp [s]
    rw [sum_inner]
    have hdiag : ∀ i : Fin m,
        inner ℝ (c i • w i) (∑ j : Fin m, c j • w j) = c i ^ 2 * ‖w i‖ ^ 2 := by
      intro i
      rw [inner_sum]
      rw [Finset.sum_eq_single i]
      · rw [inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq]
        simp [sq, mul_assoc]
      · intro j _ hji
        rw [inner_smul_left, inner_smul_right, horth i j hji.symm]
        simp
      · intro hi
        exact (hi (Finset.mem_univ i)).elim
    simp_rw [hdiag]
    refine Finset.sum_le_sum fun i _ => ?_
    nlinarith [sq_nonneg (c i), hnorm i]
  rw [he, one_pow, hinner_es] at hnonneg
  linarith

end Conjectures.Goldbach.FerrPrimeSineRankResidualAux

theorem Conjectures.Goldbach.FerrPrimeSineRankResidual : (by
  classical
  exact
    ∀ N : ℕ, 8 ≤ N → Even N →
    let X := Finset.Ico 1 (N / 2)
    let K := Finset.range N
    let P := fun x : ℕ => if x.Prime then (1 : ℝ) else 0
    let d := fun x : ℕ => P x - P (N-x)
    let S := fun (w : ℕ → ℝ) (k : ℕ) => ∑ x ∈ X, w x * d x * Real.sin (2 * Real.pi * (k:ℝ) * (x:ℝ) / (N:ℝ))
    ∀ m : ℕ, ∀ A : Fin m → Finset ℕ, (∀ i, A i ⊆ X) →
    (∀ i j, i ≠ j → Disjoint (A i) (A j)) →
    let F := fun i : Fin m => S (fun x => if x ∈ A i then 1 else 0)
    let M := fun i => ∑ x ∈ A i, (P x + P (N-x))
    let H := fun i => ∑ x ∈ A i, P x * P (N-x)
    (∀ i, 0 < M i) → ∀ r : ℕ, ∀ b : Fin r → ℕ → ℝ, ∀ a : Fin m → Fin r → ℝ,
    (N:ℝ) * ((m:ℝ) - (r:ℝ) - 2 * (∑ i : Fin m, H i / M i)) ≤
      2 * ∑ i : Fin m, (∑ k ∈ K, (F i k - ∑ j : Fin r, a i j * b j k)^2) / M i) := by
  classical
  intro N hN hNeven X K P d S m A hAsub hAdisj F M H hMpos r b a
  let E := EuclideanSpace ℝ (Fin N)
  let u : Fin m → E := fun i =>
    WithLp.toLp 2 (fun k : Fin N => F i k.val / Real.sqrt (M i))
  let bVec : Fin r → E := fun j =>
    WithLp.toLp 2 (fun k : Fin N => b j k.val)
  let v : Fin m → E := fun i =>
    WithLp.toLp 2 (fun k : Fin N => (∑ j : Fin r, a i j * b j k.val) / Real.sqrt (M i))
  -- Step 1: Simplify F i k to a sum over A i
  have hF_eq : ∀ (i : Fin m) (k : ℕ),
      F i k = ∑ x ∈ A i, d x * Real.sin (2 * Real.pi * (k : ℝ) * (x : ℝ) / (N : ℝ)) := by
    intro i k
    dsimp [F, S]
    have h1 : ∑ x ∈ X, (if x ∈ A i then (1 : ℝ) else 0) * d x *
        Real.sin (2 * Real.pi * (k : ℝ) * (x : ℝ) / (N : ℝ)) =
        ∑ x ∈ X, if x ∈ A i then d x * Real.sin (2 * Real.pi * (k : ℝ) * (x : ℝ) / (N : ℝ)) else 0 := by
      refine Finset.sum_congr rfl fun x _ => ?_
      split_ifs <;> ring
    rw [h1, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr (hAsub i)]
  -- Step 2: Inner products of u i and u j
  have hF_inner : ∀ i j : Fin m,
      ∑ k ∈ K, F i k * F j k =
      if i = j then ((N : ℝ) / 2) * (M i - 2 * H i) else 0 := by
    intro i j
    simp_rw [hF_eq]
    have hexp : ∑ k ∈ K,
        (∑ x ∈ A i, d x * Real.sin (2 * Real.pi * (k : ℝ) * (x : ℝ) / (N : ℝ))) *
        (∑ y ∈ A j, d y * Real.sin (2 * Real.pi * (k : ℝ) * (y : ℝ) / (N : ℝ))) =
        ∑ x ∈ A i, ∑ y ∈ A j, (d x * d y) *
          ∑ k ∈ K, Real.sin (2 * Real.pi * (k : ℝ) * (x : ℝ) / (N : ℝ)) *
            Real.sin (2 * Real.pi * (k : ℝ) * (y : ℝ) / (N : ℝ)) := by
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    rw [hexp]
    have hsin : ∀ x ∈ A i, ∀ y ∈ A j,
        ∑ k ∈ K, Real.sin (2 * Real.pi * (k : ℝ) * (x : ℝ) / (N : ℝ)) *
          Real.sin (2 * Real.pi * (k : ℝ) * (y : ℝ) / (N : ℝ)) =
        if x = y then (N : ℝ) / 2 else 0 := fun x hx y hy =>
      Conjectures.Goldbach.FerrPrimeSineRankResidualAux.sum_sin_mul_sin_eq
        N hN hNeven (hAsub i hx) (hAsub j hy)
    split_ifs with hij
    · subst hij
      have hsum : ∑ x ∈ A i, ∑ y ∈ A i, (d x * d y) *
          ∑ k ∈ K, Real.sin (2 * Real.pi * (k : ℝ) * (x : ℝ) / (N : ℝ)) *
            Real.sin (2 * Real.pi * (k : ℝ) * (y : ℝ) / (N : ℝ)) =
          ∑ x ∈ A i, d x ^ 2 * ((N : ℝ) / 2) := by
        refine Finset.sum_congr rfl fun x hx => ?_
        rw [Finset.sum_eq_single x]
        · rw [hsin x hx x hx]; simp [sq]
        · intro y hy hyx
          rw [hsin x hx y hy]; simp [hyx.symm]
        · intro hnx
          exact (hnx hx).elim
      rw [hsum, ← Finset.sum_mul, mul_comm]
      congr 1
      have hd_sq : ∀ x : ℕ, d x ^ 2 = (P x + P (N - x)) - 2 * (P x * P (N - x)) := by
        intro x
        dsimp [d, P]
        split_ifs <;> ring
      simp_rw [hd_sq, Finset.sum_sub_distrib, ← Finset.mul_sum]
      rfl
    · refine Finset.sum_eq_zero fun x hx => Finset.sum_eq_zero fun y hy => ?_
      have hxy : x ≠ y := by
        intro heq
        subst heq
        exact Finset.disjoint_left.mp (hAdisj i j hij) hx hy
      rw [hsin x hx y hy]; simp [hxy]
  have hu_inner : ∀ i j : Fin m,
      inner ℝ (u i) (u j) =
      if i = j then ((N : ℝ) / 2) * (1 - 2 * (H i / M i)) else 0 := by
    intro i j
    rw [PiLp.inner_apply]
    have hsum : ∑ k : Fin N, inner ℝ (u i k) (u j k) =
        (∑ k ∈ K, F i k * F j k) / (Real.sqrt (M i) * Real.sqrt (M j)) := by
      have h1 : ∑ k : Fin N, inner ℝ (u i k) (u j k) =
          ∑ k : Fin N, (F i k.val * F j k.val) / (Real.sqrt (M i) * Real.sqrt (M j)) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        dsimp [u]
        simp only [conj_trivial]
        ring
      rw [h1, ← Finset.sum_div, Fin.sum_univ_eq_sum_range (fun k => F i k * F j k) N]
    rw [hsum, hF_inner i j]
    split_ifs with hij
    · subst hij
      have hMne : M i ≠ 0 := ne_of_gt (hMpos i)
      rw [Real.mul_self_sqrt (le_of_lt (hMpos i))]
      field_simp [hMne]
    · simp
  have hu_orth : ∀ i j : Fin m, i ≠ j → inner ℝ (u i) (u j) = 0 := by
    intro i j hij
    rw [hu_inner i j]; simp [hij]
  have hu_norm_sq : ∀ i : Fin m, ‖u i‖ ^ 2 = ((N : ℝ) / 2) * (1 - 2 * (H i / M i)) := by
    intro i
    rw [← real_inner_self_eq_norm_sq, hu_inner i i]; simp
  have hH_nonneg : ∀ i : Fin m, 0 ≤ H i := by
    intro i
    refine Finset.sum_nonneg fun x _ => mul_nonneg ?_ ?_ <;> (dsimp [P]; split_ifs <;> norm_num)
  have hu_norm_sq_le : ∀ i : Fin m, ‖u i‖ ^ 2 ≤ (N : ℝ) / 2 := by
    intro i
    rw [hu_norm_sq i]
    have hHM : 0 ≤ H i / M i := div_nonneg (hH_nonneg i) (le_of_lt (hMpos i))
    have hN0 : (0 : ℝ) ≤ (N : ℝ) / 2 := by positivity
    nlinarith
  -- Step 3: Subspace V = span (range bVec) and its orthonormal basis
  let V : Submodule ℝ E := Submodule.span ℝ (Set.range bVec)
  let s : ℕ := Module.finrank ℝ V
  have hs_le : s ≤ r := by
    calc s ≤ (Set.range bVec).toFinset.card := finrank_span_le_card (Set.range bVec)
      _ ≤ (Finset.univ.image bVec).card := by
          refine Finset.card_le_card fun x hx => ?_
          rw [Set.mem_toFinset] at hx
          rcases hx with ⟨j, rfl⟩
          exact Finset.mem_image_of_mem bVec (Finset.mem_univ j)
      _ ≤ (Finset.univ : Finset (Fin r)).card := Finset.card_image_le
      _ = r := Fintype.card_fin r
  let e : OrthonormalBasis (Fin s) ℝ V := stdOrthonormalBasis ℝ V
  have hv_mem : ∀ i : Fin m, v i ∈ V := by
    intro i
    have hv_eq : v i = ∑ j : Fin r, (a i j / Real.sqrt (M i)) • bVec j := by
      have hlin : ∀ (t : Finset (Fin r)) (k : Fin N),
          (∑ j ∈ t, (a i j / Real.sqrt (M i)) • bVec j) k =
            ∑ j ∈ t, (a i j / Real.sqrt (M i)) * b j k.val := by
        intro t k
        refine Finset.induction_on t ?_ ?_
        · simp
        · intro j t hjt ih
          rw [Finset.sum_insert hjt, Finset.sum_insert hjt]
          change ((a i j / Real.sqrt (M i)) • bVec j) k +
            (∑ x ∈ t, (a i x / Real.sqrt (M i)) • bVec x) k = _
          rw [ih]
          rfl
      ext k
      rw [hlin Finset.univ k]
      change (∑ j : Fin r, a i j * b j k.val) / Real.sqrt (M i) = _
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [hv_eq]
    refine Submodule.sum_mem V fun j _ => Submodule.smul_mem V _ ?_
    exact Submodule.subset_span ⟨j, rfl⟩
  -- Step 4: Orthogonal projection lower bound for each i
  have hproj_lb : ∀ i : Fin m,
      ‖u i‖ ^ 2 - ∑ l : Fin s, (inner ℝ (u i) (e l : E)) ^ 2 ≤ ‖u i - v i‖ ^ 2 := by
    intro i
    let p : E := ∑ l : Fin s, inner ℝ (u i) (e l : E) • (e l : E)
    have hp_mem : p ∈ V :=
      Submodule.sum_mem V fun l _ => Submodule.smul_mem V _ (e l).2
    have hp_norm_sq : ‖p‖ ^ 2 = ∑ l : Fin s, (inner ℝ (u i) (e l : E)) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq]
      dsimp [p]
      rw [sum_inner]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [inner_sum, Finset.sum_eq_single l]
      · rw [inner_smul_left, inner_smul_right]
        have h1 : inner ℝ (e l : E) (e l : E) = 1 := by
          rw [real_inner_self_eq_norm_sq, show ‖(e l : E)‖ = 1 from e.orthonormal.1 l, one_pow]
        rw [h1]
        simp [sq]
      · intro l' _ hll'
        rw [inner_smul_left, inner_smul_right]
        have h0 : inner ℝ (e l : E) (e l' : E) = 0 := by
          have := e.orthonormal.2 hll'.symm
          simpa using this
        rw [h0]
        simp
      · intro hl
        exact (hl (Finset.mem_univ l)).elim
    have horth_el : ∀ l : Fin s, inner ℝ (u i - p) (e l : E) = 0 := by
      intro l
      rw [inner_sub_left]
      dsimp [p]
      rw [sum_inner, Finset.sum_eq_single l]
      · rw [inner_smul_left]
        have h1 : inner ℝ (e l : E) (e l : E) = 1 := by
          rw [real_inner_self_eq_norm_sq, show ‖(e l : E)‖ = 1 from e.orthonormal.1 l, one_pow]
        rw [h1]
        simp
      · intro l' _ hll'
        rw [inner_smul_left]
        have h0 : inner ℝ (e l' : E) (e l : E) = 0 := by
          have := e.orthonormal.2 hll'
          simpa using this
        rw [h0]
        simp
      · intro hl
        exact (hl (Finset.mem_univ l)).elim
    have horth_V : ∀ w ∈ V, inner ℝ (u i - p) w = 0 := by
      intro w hw
      have hw_eq : (⟨w, hw⟩ : V) = ∑ l : Fin s, e.repr ⟨w, hw⟩ l • e l :=
        (e.sum_repr ⟨w, hw⟩).symm
      have hw_val : w = ∑ l : Fin s, e.repr ⟨w, hw⟩ l • (e l : E) := by
        simpa using congrArg Subtype.val hw_eq
      rw [hw_val, inner_sum]
      refine Finset.sum_eq_zero fun l _ => ?_
      rw [inner_smul_right, horth_el l, mul_zero]
    have hsplit : ‖u i - v i‖ ^ 2 = ‖u i - p‖ ^ 2 + ‖p - v i‖ ^ 2 := by
      have hsub : u i - v i = (u i - p) + (p - v i) := by abel
      rw [hsub, norm_add_sq_real, horth_V (p - v i) (V.sub_mem hp_mem (hv_mem i))]
      ring
    have hpyth : ‖u i‖ ^ 2 = ‖u i - p‖ ^ 2 + ‖p‖ ^ 2 := by
      have hadd : u i = (u i - p) + p := by abel
      conv_lhs => rw [hadd]
      rw [norm_add_sq_real, horth_V p hp_mem]
      ring
    have hnonneg : 0 ≤ ‖p - v i‖ ^ 2 := sq_nonneg _
    linarith
  -- Step 5: Bessel bound for each basis vector e l
  let w : Fin m → E := fun i => if ‖u i‖ = 0 then 0 else (‖u i‖⁻¹) • u i
  have hw_orth : ∀ i j : Fin m, i ≠ j → inner ℝ (w i) (w j) = 0 := by
    intro i j hij
    dsimp [w]
    split_ifs
    · simp
    · simp
    · simp
    · rw [inner_smul_left, inner_smul_right, hu_orth i j hij]
      simp
  have hw_norm : ∀ i : Fin m, ‖w i‖ ^ 2 ≤ 1 := by
    intro i
    dsimp [w]
    split_ifs with h0
    · norm_num
    · rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_nonneg (norm_nonneg _), inv_mul_cancel₀ h0]
      norm_num
  have hbessel : ∀ l : Fin s,
      ∑ i : Fin m, (inner ℝ (u i) (e l : E)) ^ 2 ≤ (N : ℝ) / 2 := by
    intro l
    have hterm_le : ∀ i : Fin m,
        (inner ℝ (u i) (e l : E)) ^ 2 ≤ ((N : ℝ) / 2) * (inner ℝ (w i) (e l : E)) ^ 2 := by
      intro i
      by_cases h0 : ‖u i‖ = 0
      · have hui0 : u i = 0 := norm_eq_zero.mp h0
        rw [hui0, inner_zero_left]
        have : 0 ≤ ((N : ℝ) / 2) * (inner ℝ (w i) (e l : E)) ^ 2 := by positivity
        simpa using this
      · have hw_eq : w i = (‖u i‖⁻¹) • u i := by dsimp [w]; simp [h0]
        rw [hw_eq, inner_smul_left]
        simp only [conj_trivial]
        have hsq : (inner ℝ (u i) (e l : E)) ^ 2 =
            ‖u i‖ ^ 2 * (‖u i‖⁻¹ * inner ℝ (u i) (e l : E)) ^ 2 := by
          field_simp [h0]
        rw [hsq]
        exact mul_le_mul_of_nonneg_right (hu_norm_sq_le i) (sq_nonneg _)
    have he_norm : ‖(e l : E)‖ = 1 := e.orthonormal.1 l
    have hsum_le : ∑ i : Fin m, (inner ℝ (w i) (e l : E)) ^ 2 ≤ 1 :=
      Conjectures.Goldbach.FerrPrimeSineRankResidualAux.sum_inner_sq_le_one_of_pairwise_orth
        w hw_orth hw_norm (e l : E) he_norm
    calc ∑ i : Fin m, (inner ℝ (u i) (e l : E)) ^ 2
        ≤ ∑ i : Fin m, ((N : ℝ) / 2) * (inner ℝ (w i) (e l : E)) ^ 2 :=
          Finset.sum_le_sum fun i _ => hterm_le i
      _ = ((N : ℝ) / 2) * ∑ i : Fin m, (inner ℝ (w i) (e l : E)) ^ 2 := by
          rw [← Finset.mul_sum]
      _ ≤ ((N : ℝ) / 2) * 1 := by
          exact mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = (N : ℝ) / 2 := mul_one _
  -- Step 6: Combine sums and rewrite ‖u i - v i‖ ^ 2
  have hsum_proj : ∑ i : Fin m, ∑ l : Fin s, (inner ℝ (u i) (e l : E)) ^ 2 ≤
      (r : ℝ) * ((N : ℝ) / 2) := by
    rw [Finset.sum_comm]
    calc ∑ l : Fin s, ∑ i : Fin m, (inner ℝ (u i) (e l : E)) ^ 2
        ≤ ∑ _l : Fin s, ((N : ℝ) / 2) := Finset.sum_le_sum fun l _ => hbessel l
      _ = (s : ℝ) * ((N : ℝ) / 2) := by simp
      _ ≤ (r : ℝ) * ((N : ℝ) / 2) := by
          have hs_real : (s : ℝ) ≤ (r : ℝ) := by exact_mod_cast hs_le
          exact mul_le_mul_of_nonneg_right hs_real (by positivity)
  have hsum_res : ∑ i : Fin m, ‖u i‖ ^ 2 - (r : ℝ) * ((N : ℝ) / 2) ≤
      ∑ i : Fin m, ‖u i - v i‖ ^ 2 := by
    have h1 : ∑ i : Fin m, (‖u i‖ ^ 2 - ∑ l : Fin s, (inner ℝ (u i) (e l : E)) ^ 2) ≤
        ∑ i : Fin m, ‖u i - v i‖ ^ 2 :=
      Finset.sum_le_sum fun i _ => hproj_lb i
    rw [Finset.sum_sub_distrib] at h1
    linarith
  have hsum_u_norm : ∑ i : Fin m, ‖u i‖ ^ 2 =
      ((N : ℝ) / 2) * ((m : ℝ) - 2 * ∑ i : Fin m, H i / M i) := by
    simp_rw [hu_norm_sq, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, ← Finset.mul_sum]
  have hres_eq : ∀ i : Fin m,
      ‖u i - v i‖ ^ 2 = (∑ k ∈ K, (F i k - ∑ j : Fin r, a i j * b j k) ^ 2) / M i := by
    intro i
    rw [EuclideanSpace.norm_sq_eq]
    have h1 : ∑ k : Fin N, ‖(u i - v i) k‖ ^ 2 =
        ∑ k : Fin N, (F i k.val - ∑ j : Fin r, a i j * b j k.val) ^ 2 / M i := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Real.norm_eq_abs, sq_abs]
      change ((u i).ofLp k - (v i).ofLp k) ^ 2 = _
      dsimp [u, v]
      rw [← sub_div, div_pow, Real.sq_sqrt (le_of_lt (hMpos i))]
    rw [h1, ← Finset.sum_div,
      Fin.sum_univ_eq_sum_range (fun k => (F i k - ∑ j : Fin r, a i j * b j k) ^ 2) N]
  simp_rw [hres_eq] at hsum_res
  rw [hsum_u_norm] at hsum_res
  linarith
