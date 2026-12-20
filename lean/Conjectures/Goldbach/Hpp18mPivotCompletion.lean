import Mathlib

open Matrix

theorem Conjectures.Goldbach.Hpp18mPivotCompletion : (by
  classical
  exact
    ∀ (m : ℕ) (P : Matrix (Fin m) (Fin m) ℤ) (D : ℤ) (U : Fin m → Fin m → Set ℤ)
      (r : Fin m → ℤ) (h : Fin m), 0 < D → 0 < r h →
      ((∃ Y : Matrix (Fin m) (Fin m) ℤ,
        (∀ i j, Y i j ∈ U i j) ∧ (∀ i, D * Y i i - P i i = r i) ∧
        ((D • Y - P).map (fun z : ℤ => (z : ℚ))).PosSemidef ∧
        ((D • Y - P).map (fun z : ℤ => (z : ℚ))).rank = 1) ↔
       (∃ u : Fin m → ℤ, u h = r h ∧ (∀ i, (u i)^2 = r h * r i) ∧
         ∀ i j, ∃ z ∈ U i j, u i * u j = r h * (D*z - P i j)))) := by
  classical
  intro m P D U r h hD hh
  let Z := fun (Y : Matrix (Fin m) (Fin m) ℤ) => D • Y - P
  let Q := fun Y => (Z Y).map (fun z : ℤ => (z : ℚ))
  have hZ (Y : Matrix (Fin m) (Fin m) ℤ) (i j : Fin m) :
      Z Y i j = D*Y i j-P i j := by
    change (D • Y) i j - P i j = D*Y i j-P i j
    rw [Matrix.smul_apply,smul_eq_mul]
  have hQ (Y : Matrix (Fin m) (Fin m) ℤ) (i j : Fin m) :
      Q Y i j = (Z Y i j:ℚ) := rfl
  change (∃ Y : Matrix (Fin m) (Fin m) ℤ, (∀ i j,Y i j ∈ U i j) ∧
    (∀ i,D*Y i i-P i i=r i) ∧ (Q Y).PosSemidef ∧ (Q Y).rank=1) ↔
    (∃ u : Fin m → ℤ, u h=r h ∧ (∀ i,(u i)^2=r h*r i) ∧
      ∀ i j,∃ z ∈ U i j,u i*u j=r h*(D*z-P i j))
  constructor
  · rintro ⟨Y,hU,hdiag,hPSD,hr⟩
    let u := fun i => Z Y i h
    have hs (i : Fin m) : Q Y h i = Q Y i h := by
      have hsym := congrArg (fun T : Matrix (Fin m) (Fin m) ℚ => T i h) hPSD.isHermitian.eq
      simpa using hsym
    have hpiv (i j : Fin m) : u i * u j = r h * Z Y i j := by
      let A := (Q Y).submatrix ![h,i] ![h,j]
      have hle : A.rank ≤ 1 := hr ▸ Matrix.rank_submatrix_le (Q Y) ![h,i] ![h,j]
      have hz : A.det = 0 := by
        by_contra hn
        have h2 := Matrix.rank_of_det_ne_zero hn
        simp only [Fintype.card_fin] at h2
        omega
      have hz' : Q Y h h*Q Y i j-Q Y h j*Q Y i h = 0 := by
        rw [Matrix.det_fin_two] at hz
        exact hz
      have he := (sub_eq_zero.mp hz').symm
      rw [hs j, mul_comm (Q Y j h), hQ Y h h, hZ Y h h, hdiag h] at he
      simp only [hQ] at he
      exact_mod_cast he
    refine ⟨u, (hZ Y h h).trans (hdiag h), ?_, ?_⟩
    · intro i
      simpa [pow_two,hZ,hdiag] using hpiv i i
    · intro i j
      exact ⟨Y i j,hU i j, (hpiv i j).trans (congrArg (r h * ·) (hZ Y i j))⟩
  · rintro ⟨u,huh,huSq,huRep⟩
    choose y hyMem hyProd using huRep
    let Y : Matrix (Fin m) (Fin m) ℤ := y
    have hdiag (i : Fin m) : D*Y i i-P i i = r i := by
      apply mul_left_cancel₀ (ne_of_gt hh)
      calc
        _ = u i*u i := (hyProd i i).symm
        _ = r h*r i := by simpa only [pow_two] using huSq i
    let v : Fin m → ℚ := fun i => (u i:ℚ)
    let a : ℚ := (r h:ℚ)
    have ha : 0 < a := by dsimp [a]; exact_mod_cast hh
    have hrep : Q Y = a⁻¹ • Matrix.vecMulVec v v := by
      ext i j
      change (Z Y i j:ℚ) = a⁻¹*(v i*v j)
      have hProd : v i*v j = a*(Z Y i j:ℚ) := by
        rw [hZ]
        dsimp [v,a]
        exact_mod_cast hyProd i j
      field_simp [ne_of_gt ha]
      linarith only [hProd]
    have hPSD' : (Matrix.vecMulVec v v).PosSemidef := by
      simpa using Matrix.posSemidef_vecMulVec_self_star v
    have hPSD : (Q Y).PosSemidef := hrep.symm ▸ hPSD'.smul (inv_nonneg.mpr ha.le)
    have hupper : (Q Y).rank ≤ 1 := by
      rw [hrep, ← Matrix.smul_vecMulVec]
      exact Matrix.rank_vecMulVec_le _ _
    have hlower : 1 ≤ (Q Y).rank := by
      let H : Matrix (Fin 1) (Fin 1) ℚ :=
        (Q Y).submatrix (fun _ => h) (fun _ => h)
      have hne : H.det ≠ 0 := by
        rw [Matrix.det_fin_one]
        change Q Y h h ≠ 0
        rw [hQ,hZ,hdiag h]
        exact ne_of_gt ha
      have hr := Matrix.rank_of_det_ne_zero hne
      simp only [Fintype.card_fin] at hr
      exact hr ▸ Matrix.rank_submatrix_le (Q Y) (fun _ : Fin 1 => h) (fun _ : Fin 1 => h)
    exact ⟨Y,hyMem,hdiag,hPSD,le_antisymm hupper hlower⟩
