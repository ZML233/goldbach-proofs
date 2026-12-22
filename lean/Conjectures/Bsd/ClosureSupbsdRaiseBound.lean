import Mathlib

theorem Conjectures.Bsd.ClosureSupbsdRaiseBound : (
by classical exact ∀ {m : ℕ} {B : Matrix (Fin m) (Fin m) ℝ}, B.PosSemidef → ∀ {R c : ℝ}, ((∑ i : Fin m, ∑ j : Fin m, ‖B i j‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)) ≤ R → ∀ (f : Matrix (Fin m) (Fin m) ℝ → ℝ), (∀ {X : Matrix (Fin m) (Fin m) ℝ} {v : Fin m → ℝ} {a t : ℝ}, X.IsSymm → ((∑ i : Fin m, ∑ j : Fin m, ‖X i j‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)) ≤ R + m * R → v ⬝ᵥ v = 1 → Matrix.mulVec X v = a • v → 0 ≤ a → a ≤ R → 0 ≤ t → t ≤ R → f X ≤ f (X + t • Matrix.vecMulVec v v) + c) → f B ≤ f (R • (1 : Matrix (Fin m) (Fin m) ℝ)) + m * c
) := by
  intro m B hB R c hR f hf
  let _ : NormedAddCommGroup (Matrix (Fin m) (Fin m) ℝ) := Matrix.frobeniusNormedAddCommGroup
  let _ : NormedSpace ℝ (Matrix (Fin m) (Fin m) ℝ) := Matrix.frobeniusNormedSpace
  have hRB : ‖B‖ ≤ R := by rw [Matrix.frobenius_norm_def]; exact hR
  have hR0 : 0 ≤ R := (norm_nonneg _).trans hRB
  set U := hB.1.eigenvectorUnitary with hUdef
  set v : Fin m → Fin m → ℝ := fun j => ⇑(hB.1.eigenvectorBasis j) with hvdef
  set a : Fin m → ℝ := hB.1.eigenvalues with hadef
  have hU1 : (U : Matrix (Fin m) (Fin m) ℝ) * star (U : Matrix (Fin m) (Fin m) ℝ) = 1 :=
    Matrix.mem_unitaryGroup_iff.mp U.2
  have hU2 : star (U : Matrix (Fin m) (Fin m) ℝ) * (U : Matrix (Fin m) (Fin m) ℝ) = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp U.2
  have hcomp : ∑ j, Matrix.vecMulVec (v j) (v j) = 1 := by
    ext k l
    have := congrFun (congrFun hU1 k) l
    simp only [Matrix.mul_apply, Matrix.star_apply, hUdef, Matrix.IsHermitian.eigenvectorUnitary_apply,
      star_trivial] at this
    simp only [Matrix.sum_apply, Matrix.vecMulVec_apply, hvdef]
    exact this
  have horth : ∀ i j, v i ⬝ᵥ v j = if i = j then 1 else 0 := by
    intro i j
    have := congrFun (congrFun hU2 i) j
    simp only [Matrix.mul_apply, Matrix.star_apply, hUdef, Matrix.IsHermitian.eigenvectorUnitary_apply,
      star_trivial, Matrix.one_apply] at this
    simp only [dotProduct, hvdef]
    exact this
  have hunit : ∀ i, v i ⬝ᵥ v i = 1 := fun i => by rw [horth]; simp
  have heig : ∀ j, Matrix.mulVec B (v j) = a j • v j := fun j => hB.1.mulVec_eigenvectorBasis j
  have ha0 : ∀ j, 0 ≤ a j := fun j => hB.eigenvalues_nonneg j
  have hnv : ∀ j, ‖Matrix.vecMulVec (v j) (v j)‖ = 1 := by
    intro j
    rw [Matrix.frobenius_norm_def]
    have e : ∑ i, ∑ k, ‖Matrix.vecMulVec (v j) (v j) i k‖ ^ (2 : ℝ) = (v j ⬝ᵥ v j) ^ 2 := by
      simp only [Matrix.vecMulVec_apply, Real.norm_eq_abs, Real.rpow_two, sq_abs, dotProduct, sq,
        Finset.sum_mul_sum]
      refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun k _ => ?_))
      rw [abs_mul_abs_self]
      ring
    rw [e, hunit, one_pow, Real.one_rpow]
  have haR : ∀ j, a j ≤ R := by
    intro j
    have h1 : B * Matrix.vecMulVec (v j) (v j) = a j • Matrix.vecMulVec (v j) (v j) := by
      rw [Matrix.mul_vecMulVec, heig, Matrix.smul_vecMulVec]
    have h2 := Matrix.frobenius_norm_mul B (Matrix.vecMulVec (v j) (v j))
    rw [h1, norm_smul, hnv, mul_one, mul_one, Real.norm_eq_abs] at h2
    exact (le_abs_self _).trans (h2.trans hRB)
  have hB_eq : B = ∑ j, a j • Matrix.vecMulVec (v j) (v j) := by
    calc B = B * 1 := (mul_one B).symm
      _ = ∑ j, B * Matrix.vecMulVec (v j) (v j) := by rw [← hcomp, Finset.mul_sum]
      _ = _ := by
        refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [Matrix.mul_vecMulVec, heig, Matrix.smul_vecMulVec]
  have hBsymm : ∀ i j, B j i = B i j := by
    intro i j
    have := congrFun (congrFun hB.1 i) j
    simpa [Matrix.conjTranspose_apply] using this
  let X : Finset (Fin m) → Matrix (Fin m) (Fin m) ℝ := fun s =>
    B + ∑ j ∈ s, (R - a j) • Matrix.vecMulVec (v j) (v j)
  have hXsymm : ∀ s, (X s).IsSymm := by
    intro s
    refine Matrix.IsSymm.ext (fun i k => ?_)
    simp only [X, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
      smul_eq_mul, hBsymm i k]
    congr 1
    refine Finset.sum_congr rfl (fun j _ => ?_)
    ring
  have hXnorm : ∀ s, ‖X s‖ ≤ R + m * R := by
    intro s
    have h1 : ‖X s‖ ≤ ‖B‖ + ∑ j ∈ s, (R - a j) := by
      refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
      refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl (fun j _ => ?_)))
      rw [norm_smul, hnv, mul_one, Real.norm_eq_abs, abs_of_nonneg (by linarith [haR j])]
    have h2 : ∑ j ∈ s, (R - a j) ≤ ∑ j ∈ s, R := Finset.sum_le_sum (fun j _ => by linarith [ha0 j])
    have h3 : ∑ j ∈ s, R = s.card * R := by rw [Finset.sum_const, nsmul_eq_mul]
    have h4 : (s.card : ℝ) ≤ m := by
      have := Finset.card_le_univ s
      simp only [Fintype.card_fin] at this
      exact_mod_cast this
    have h5 : (s.card : ℝ) * R ≤ m * R := mul_le_mul_of_nonneg_right h4 hR0
    linarith
  have hXeig : ∀ s, ∀ i ∉ s, Matrix.mulVec (X s) (v i) = a i • v i := by
    intro s i hi
    have hz : ∀ j ∈ s, Matrix.mulVec ((R - a j) • Matrix.vecMulVec (v j) (v j)) (v i) = 0 := by
      intro j hj
      have hji : j ≠ i := fun h => hi (h ▸ hj)
      have ho := horth j i
      rw [if_neg hji] at ho
      ext k
      simp only [Matrix.mulVec, dotProduct, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul,
        Pi.zero_apply]
      have e : ∑ x, (R - a j) * (v j k * v j x) * v i x = (R - a j) * v j k * (v j ⬝ᵥ v i) := by
        simp only [dotProduct, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun x _ => ?_)
        ring
      rw [e, ho, mul_zero]
    have hsum : Matrix.mulVec (∑ j ∈ s, (R - a j) • Matrix.vecMulVec (v j) (v j)) (v i) = 0 := by
      induction s using Finset.induction_on with
      | empty => simp
      | insert j s hj ih =>
        rw [Finset.sum_insert hj, Matrix.add_mulVec, hz j (Finset.mem_insert_self _ _),
          ih (fun h => hi (Finset.mem_insert_of_mem h)) (fun j' hj' => hz j' (Finset.mem_insert_of_mem hj'))]
        exact add_zero 0
    simp only [X]
    rw [Matrix.add_mulVec, heig, hsum, add_zero]
  have key : ∀ s : Finset (Fin m), f B ≤ f (X s) + s.card * c := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [X]
    | insert i s hi ih =>
      have hstep := hf (X := X s) (v := v i) (a := a i) (t := R - a i) (hXsymm s)
        (by rw [← Matrix.frobenius_norm_def]; exact hXnorm s) (hunit i) (hXeig s i hi) (ha0 i)
        (haR i) (by linarith [haR i]) (by linarith [ha0 i])
      have hX : X (insert i s) = X s + (R - a i) • Matrix.vecMulVec (v i) (v i) := by
        simp only [X, Finset.sum_insert hi]
        abel
      rw [hX, Finset.card_insert_of_notMem hi]
      push_cast
      linarith
  have hfin := key Finset.univ
  have hXu : X Finset.univ = R • (1 : Matrix (Fin m) (Fin m) ℝ) := by
    simp only [X]
    rw [← hcomp, Finset.smul_sum]
    conv_lhs => rw [hB_eq]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [← add_smul]
    congr 1
    ring
  rw [hXu, Finset.card_univ, Fintype.card_fin] at hfin
  exact hfin
