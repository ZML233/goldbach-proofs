import Mathlib

open Matrix

private theorem signTable_cases (s : ZMod 2) : s = 0 ∨ s = 1 := by
  fin_cases s
  · left; rfl
  · right; rfl

private def signTable_apply (s : ZMod 2) (a : ℤ) := if s=0 then a else -a

private theorem signTable_mul (s t : ZMod 2) (d a b : ℤ) :
    d*signTable_apply s a*signTable_apply t b = if s=t then d*a*b else -(d*a*b) := by
  rcases signTable_cases s with rfl | rfl <;> rcases signTable_cases t with rfl | rfl <;>
    simp [signTable_apply]

private theorem signTable_rankPivot {n : ℕ} (R : Matrix (Fin n) (Fin n) ℤ) (h i j : Fin n)
    (hPSD : (R.map (fun z : ℤ => (z:ℚ))).PosSemidef)
    (hRank : (R.map (fun z : ℤ => (z:ℚ))).rank=1) :
    R i h * R j h = R h h * R i j := by
  let Q := R.map (fun z : ℤ => (z:ℚ))
  have hsym : Q h j = Q j h := by
    have h := congrArg (fun T : Matrix (Fin n) (Fin n) ℚ => T j h) hPSD.isHermitian.eq
    simpa [Q] using h
  let A := Q.submatrix ![h,i] ![h,j]
  have hle : A.rank ≤ 1 := hRank ▸ Matrix.rank_submatrix_le Q ![h,i] ![h,j]
  have hz : A.det = 0 := by
    by_contra hn
    have h2 := Matrix.rank_of_det_ne_zero hn
    simp only [Fintype.card_fin] at h2
    omega
  rw [Matrix.det_fin_two] at hz
  change Q h h*Q i j-Q h j*Q i h=0 at hz
  have he := (sub_eq_zero.mp hz).symm
  rw [hsym,mul_comm (Q j h)] at he
  change (R i h:ℚ)*(R j h:ℚ)=(R h h:ℚ)*(R i j:ℚ) at he
  exact_mod_cast he

theorem Conjectures.Goldbach.Hpq18mSignTable : (by
  classical
  exact
    ∀ (n : ℕ) (d : ℤ) (a : Fin n → ℤ) (U : Fin n → Fin n → Set ℤ),
      0 < n → 0 < d → (∀ i, 0 < a i) →
      ((∃ R : Matrix (Fin n) (Fin n) ℤ, (∀ i j, R i j ∈ U i j) ∧
          (∀ i, R i i = d * (a i)^2) ∧
          (R.map (fun z : ℤ => (z : ℚ))).PosSemidef ∧
          (R.map (fun z : ℤ => (z : ℚ))).rank = 1) ↔
       (∃ s : Fin n → ZMod 2, ∀ i j,
         (if s i = s j then d * a i * a j else -(d * a i * a j)) ∈ U i j))) := by
  classical
  intro n d a U hn hd ha
  let h : Fin n := ⟨0,hn⟩
  constructor
  · rintro ⟨R,hU,hdiag,hPSD,hRank⟩
    let b := fun i => d*a h*a i
    have hsq (i : Fin n) : (R i h)^2 = (b i)^2 := by
      rw [pow_two,signTable_rankPivot R h i i hPSD hRank,hdiag h,hdiag i]
      dsimp [b]
      ring
    let s : Fin n → ZMod 2 := fun i => if R i h = b i then 0 else 1
    let v := fun i => signTable_apply (s i) (a i)
    have hp (i : Fin n) : R i h = d*a h*v i := by
      by_cases hi : R i h=b i
      · simp [s,v,hi,signTable_apply,b]
      · have hn := (sq_eq_sq_iff_eq_or_eq_neg.mp (hsq i)).resolve_left hi
        rw [hn]
        simp [s,v,hi,signTable_apply,b]
    have hpv : 0 < R h h := by rw [hdiag]; exact mul_pos hd (pow_pos (ha h) 2)
    have hR (i j : Fin n) : R i j = d*v i*v j := by
      apply mul_left_cancel₀ (ne_of_gt hpv)
      calc
        _ = R i h*R j h := (signTable_rankPivot R h i j hPSD hRank).symm
        _ = _ := by rw [hp i,hp j,hdiag]; ring
    refine ⟨s,?_⟩
    intro i j
    have he := hR i j
    change R i j = d*signTable_apply (s i) (a i)*signTable_apply (s j) (a j) at he
    rw [signTable_mul] at he
    exact he ▸ hU i j
  · rintro ⟨s,hs⟩
    let v := fun i => signTable_apply (s i) (a i)
    let R : Matrix (Fin n) (Fin n) ℤ := fun i j => d*v i*v j
    have hmem (i j : Fin n) : R i j ∈ U i j := by
      change d*signTable_apply (s i) (a i)*signTable_apply (s j) (a j) ∈ U i j
      rw [signTable_mul]
      exact hs i j
    have hdiag (i : Fin n) : R i i = d*(a i)^2 := by
      change d*v i*v i = d*(a i)^2
      by_cases hi : s i=0 <;> simp [v,signTable_apply,hi,pow_two,mul_assoc]
    let Q := R.map (fun z : ℤ => (z:ℚ))
    let z : Fin n → ℚ := fun i => (v i:ℚ)
    have hrep : Q = (d:ℚ) • Matrix.vecMulVec z z := by
      ext i j
      change ((d*v i*v j:ℤ):ℚ) = (d:ℚ)*((v i:ℚ)*(v j:ℚ))
      push_cast
      ring
    have hPSD' : (Matrix.vecMulVec z z).PosSemidef := by
      simpa using Matrix.posSemidef_vecMulVec_self_star z
    have hPSD : Q.PosSemidef := hrep.symm ▸ hPSD'.smul (by exact_mod_cast hd.le : 0 ≤ (d:ℚ))
    have hupper : Q.rank ≤ 1 := by
      rw [hrep,← Matrix.smul_vecMulVec]
      exact Matrix.rank_vecMulVec_le _ _
    have hlower : 1 ≤ Q.rank := by
      let H : Matrix (Fin 1) (Fin 1) ℚ := Q.submatrix (fun _ => h) (fun _ => h)
      have hne : H.det ≠ 0 := by
        rw [Matrix.det_fin_one]
        change (R h h:ℚ) ≠ 0
        rw [hdiag]
        have hpos : 0 < d*(a h)^2 := mul_pos hd (pow_pos (ha h) 2)
        exact_mod_cast hpos.ne'
      have hr := Matrix.rank_of_det_ne_zero hne
      simp only [Fintype.card_fin] at hr
      exact hr ▸ Matrix.rank_submatrix_le Q (fun _ : Fin 1 => h) (fun _ : Fin 1 => h)
    exact ⟨R,hmem,hdiag,hPSD,le_antisymm hupper hlower⟩
