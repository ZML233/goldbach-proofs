import Mathlib

set_option maxHeartbeats 800000 in
theorem Conjectures.Goldbach.Hpl18mSignedVolume : (by
  classical
  exact
    ∀ (S : Finset ℤ) (w : ℤ → ℤ) (d : ℕ),
    let H := fun (k : ℕ) (t : ℝ) => Matrix.of (fun i j : Fin k =>
      (∑ x ∈ S, (w x : ℝ) * (x : ℝ)^(i.val+j.val)) - (if i = j then t else 0))

    (H d 0).det = ∑ U ∈ S.powersetCard d,
      (∏ x ∈ U, (w x : ℝ)) * ∏ x ∈ U, ∏ y ∈ U.filter (fun y => x < y), ((y : ℝ)-x)^2) := by
  classical
  intro S w d H
  let gram := fun U : Finset ℤ => Matrix.of fun i j : Fin d =>
    ∑ x ∈ U, (w x : ℝ) * (x : ℝ)^(i.val+j.val)
  let row := fun (i : Fin d) (x : ℤ) (j : Fin d) =>
    (w x : ℝ) * (x : ℝ)^(i.val+j.val)
  let term := fun f : Fin d → ℤ => (Matrix.of fun i => row i (f i)).det
  let paths := fun U : Finset ℤ =>
    (Fintype.piFinset (fun _ : Fin d => U)).filter Function.Injective
  have vanish (f : Fin d → ℤ) (hf : ¬ Function.Injective f) : term f = 0 := by
    let v := fun i => (f i : ℝ)
    have eq : term f = (∏ i, ((w (f i) : ℝ) * v i ^ i.val)) *
        (Matrix.vandermonde v).det := by
      rw [← Matrix.det_mul_column]
      unfold term
      congr 1
      ext i j
      simp [row, Matrix.vandermonde_apply, v, pow_add, mul_assoc]
    rw [eq, Matrix.det_vandermonde_eq_zero_iff.mpr (by
      unfold Function.Injective at hf
      push Not at hf
      obtain ⟨i,j,eqf,ne⟩ := hf
      exact ⟨i,j,by simp [v,eqf],ne⟩), mul_zero]
  have expand (U : Finset ℤ) : (gram U).det = ∑ f ∈ paths U, term f := by
    let T := (Matrix.detRowAlternating :
      (Fin d → ℝ) [⋀^Fin d]→ₗ[ℝ] ℝ).toMultilinearMap
    have eq : gram U = Matrix.of fun i => ∑ x ∈ U, row i x := by
      ext i j
      simp [gram,row,Finset.sum_apply]
    rw [eq]
    change T (fun i => ∑ x ∈ U, row i x) = _
    rw [T.map_sum_finset (α := fun _ => ℤ) row (fun _ => U)]
    change (∑ f ∈ Fintype.piFinset (fun _ : Fin d => U), term f) = _
    unfold paths
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl ?_
    intro f _
    by_cases h : Function.Injective f
    · simp [h]
    · simp [h, vanish f h]
  let im := fun f : Fin d → ℤ => Finset.univ.image f
  have imsub {U : Finset ℤ} {f : Fin d → ℤ} (hf : f ∈ paths U) : im f ⊆ U := by
    exact Finset.image_subset_iff.mpr fun i _ => Fintype.mem_piFinset.mp
      (Finset.mem_filter.mp hf).1 i
  have imcard {U : Finset ℤ} {f : Fin d → ℤ} (hf : f ∈ paths U) : (im f).card = d := by
    unfold im
    rw [Finset.card_image_of_injective _ (Finset.mem_filter.mp hf).2]
    simp
  have hmap (f : Fin d → ℤ) (hf : f ∈ paths S) : im f ∈ S.powersetCard d :=
    Finset.mem_powersetCard.mpr ⟨imsub hf, imcard hf⟩
  have h0 : H d 0 = gram S := by ext; simp [H,gram]
  rw [h0,expand,← Finset.sum_fiberwise_of_maps_to hmap term]
  apply Finset.sum_congr rfl
  intro U hU
  obtain ⟨us,uc⟩ := Finset.mem_powersetCard.mp hU
  have fiber : ((paths S).filter fun f => im f = U) = paths U := by
    ext f
    constructor
    · intro h
      obtain ⟨hf,eq⟩ := Finset.mem_filter.mp h
      refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr ?_,(Finset.mem_filter.mp hf).2⟩
      intro i
      rw [← eq]
      exact Finset.mem_image_of_mem f (Finset.mem_univ i)
    · intro hf
      refine Finset.mem_filter.mpr ⟨?_,Finset.eq_of_subset_of_card_le (imsub hf)
        (by rw [imcard hf,uc])⟩
      obtain ⟨h1,h2⟩ := Finset.mem_filter.mp hf
      exact Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr
        (fun i => us (Fintype.mem_piFinset.mp h1 i)),h2⟩
  rw [fiber,← expand]
  let a := U.orderEmbOfFin uc
  let v := fun i => (a i : ℝ)
  let B := Matrix.vandermonde v
  have image : Finset.univ.image a = U := Finset.image_orderEmbOfFin_univ U uc
  have reindex (g : ℤ → ℝ) : (∑ x ∈ U, g x) = ∑ i, g (a i) := by
    rw [← image, Finset.sum_image a.injective.injOn]
  have prod (g : ℤ → ℝ) : (∏ x ∈ U, g x) = ∏ i, g (a i) := by
    rw [← image, Finset.prod_image a.injective.injOn]
  have fac : gram U = B.transpose * Matrix.diagonal (fun i => (w (a i) : ℝ)) * B := by
    ext i j
    rw [Matrix.mul_apply]
    simp only [gram, Matrix.of_apply, Matrix.mul_diagonal,
      Matrix.transpose_apply, B, Matrix.vandermonde_apply, v]
    rw [reindex]
    apply Finset.sum_congr rfl
    intro l _
    rw [pow_add]
    ring
  have vand : B.det ^ 2 =
      ∏ x ∈ U, ∏ y ∈ U.filter (fun y => x < y), ((y : ℝ)-x)^2 := by
    unfold B
    rw [Matrix.det_vandermonde,← Finset.prod_pow,prod]
    apply Finset.prod_congr rfl
    intro i _
    rw [← Finset.prod_pow]
    have order : U.filter (fun y => a i < y) = (Finset.Ioi i).image a := by
      ext y
      rw [Finset.mem_filter,← image, Finset.mem_image, Finset.mem_image]
      constructor
      · rintro ⟨⟨j,_,rfl⟩,h⟩
        exact ⟨j,Finset.mem_Ioi.mpr (a.lt_iff_lt.mp h),rfl⟩
      · rintro ⟨j,h,rfl⟩
        exact ⟨⟨j,Finset.mem_univ _,rfl⟩,a.strictMono (Finset.mem_Ioi.mp h)⟩
    rw [order,Finset.prod_image a.injective.injOn]
  rw [fac, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_transpose,
    ← vand,prod]
  ring
