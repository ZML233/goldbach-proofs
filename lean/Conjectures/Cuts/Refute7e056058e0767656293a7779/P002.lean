import Conjectures.Cuts.Refute7e056058e0767656293a7779.P001

noncomputable section
open scoped Classical
open Finset Filter
namespace R3


/- A finite real matrix argument for the estimates of Alweiss, Hexagon
2612.02598v2, Section 2.2. The proof uses the positive square root and
trace identities in place of a singular value decomposition. -/
open scoped MatrixOrder Matrix
open Matrix
namespace SchattenAux

variable {m n r : Type} [Fintype m] [Fintype n] [Fintype r]

def rt (P : Matrix n n ℝ) : Matrix n n ℝ := CFC.sqrt P

theorem rt_nn (P : Matrix n n ℝ) : 0 ≤ rt P := CFC.sqrt_nonneg _

theorem rt_mul (P : Matrix n n ℝ) (h : 0 ≤ P) : rt P * rt P = P :=
  CFC.sqrt_mul_sqrt_self P h

theorem rt_uniq {P S : Matrix n n ℝ} (he : S * S = P) (hs : 0 ≤ S) : rt P = S :=
  CFC.sqrt_unique he hs

def phi (P : Matrix n n ℝ) : ℝ := trace (P * rt P)

def cube (A : Matrix m n ℝ) : ℝ := phi (Aᵀ * A)

omit [Fintype n] in
theorem gram_nn (A : Matrix m n ℝ) : 0 ≤ Aᵀ * A := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact (Matrix.posSemidef_conjTranspose_mul_self A).nonneg

omit [Fintype m] in
theorem gram_nn' (A : Matrix m n ℝ) : 0 ≤ A * Aᵀ := by
  simpa only [Matrix.transpose_transpose] using gram_nn Aᵀ

omit [Fintype n] in
theorem trans_eq {A : Matrix n n ℝ} (hA : 0 ≤ A) : Aᵀ = A := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact (Matrix.nonneg_iff_posSemidef.mp hA).isHermitian

theorem mul_trace_nn {X Y : Matrix n n ℝ} (hx : 0 ≤ X) (hy : 0 ≤ Y) :
    0 ≤ trace (X * Y) := by
  have h := ((Matrix.nonneg_iff_posSemidef.mp hy).mul_mul_conjTranspose_same
    (rt X)).trace_nonneg
  rw [Matrix.conjTranspose_eq_transpose_of_trivial, trans_eq (rt_nn X),
    Matrix.trace_mul_cycle, rt_mul X hx] at h
  exact h

theorem cube_nn (A : Matrix m n ℝ) : 0 ≤ cube A :=
  mul_trace_nn (gram_nn A) (rt_nn _)

theorem tr_young_aux (X Y : Matrix n n ℝ) (hx : 0 ≤ X) (hy : 0 ≤ Y) :
    3 * trace (X * X * Y) ≤ 2 * trace (X * X * X) + trace (Y * Y * Y) := by
  have hZ : 0 ≤ (X-Y) * (X-Y) := by
    simpa only [Matrix.transpose_sub, trans_eq hx, trans_eq hy] using gram_nn (X-Y)
  have hZX := mul_trace_nn hZ hx
  have hZY := mul_trace_nn hZ hy
  simp only [sub_mul, mul_sub, Matrix.trace_sub] at hZX hZY
  have h1 := Matrix.trace_mul_cycle X Y X
  have h2 := Matrix.trace_mul_cycle X X Y
  have h3 := Matrix.trace_mul_cycle Y X Y
  have h4 := Matrix.trace_mul_cycle Y Y X
  linarith only [h1,h2,h3,h4,hZX,hZY]

theorem tr_young {P Q : Matrix n n ℝ} (hp : 0 ≤ P) (hq : 0 ≤ Q) :
    3 * trace (P * rt Q) ≤ 2 * phi P + phi Q := by
  have h := tr_young_aux _ _ (rt_nn P) (rt_nn Q)
  rw [rt_mul P hp, rt_mul Q hq] at h
  exact h

theorem phi_smul {P : Matrix n n ℝ} (hP : 0 ≤ P) {r : ℝ} (hr : 0 ≤ r) :
    phi (r • P) = r * Real.sqrt r * phi P := by
  have hs : rt (r • P) = Real.sqrt r • rt P := by
    apply rt_uniq
    · rw [smul_mul_assoc, mul_smul_comm, rt_mul P hP,
        smul_smul, Real.mul_self_sqrt hr]
    · exact ((Matrix.nonneg_iff_posSemidef.mp (rt_nn _)).smul
        (Real.sqrt_nonneg _)).nonneg
  unfold phi
  rw [hs, smul_mul_assoc, mul_smul_comm, smul_smul, Matrix.trace_smul, smul_eq_mul]

theorem cube_smul (A : Matrix m n ℝ) {r : ℝ} (hr : 0 ≤ r) :
    cube (r • A) = r ^ 3 * cube A := by
  unfold cube
  rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    phi_smul (gram_nn _) (mul_nonneg hr hr), Real.sqrt_mul_self hr]
  ring

theorem tr_blocks (A : Matrix m m ℝ) (B : Matrix m n ℝ)
    (C : Matrix n m ℝ) (D : Matrix n n ℝ) :
    trace (Matrix.fromBlocks A B C D) = trace A + trace D := by
  simp only [Matrix.trace, Fintype.sum_sum_type]
  rfl

theorem diag_nn {P : Matrix m m ℝ} {Q : Matrix n n ℝ} (hp : 0 ≤ P) (hq : 0 ≤ Q) :
    0 ≤ Matrix.fromBlocks P 0 0 Q := by
  have h := gram_nn (Matrix.fromBlocks (rt P) 0 0 (rt Q))
  simpa only [Matrix.fromBlocks_transpose, Matrix.transpose_zero, trans_eq (rt_nn P), trans_eq (rt_nn Q),
    Matrix.fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add,
    rt_mul P hp, rt_mul Q hq] using h

theorem diag_sqrt {P : Matrix m m ℝ} {Q : Matrix n n ℝ} (hp : 0 ≤ P) (hq : 0 ≤ Q) :
    rt (Matrix.fromBlocks P 0 0 Q) =
      Matrix.fromBlocks (rt P) 0 0 (rt Q) := by
  refine rt_uniq ?_ (diag_nn (rt_nn P) (rt_nn Q))
  simp only [Matrix.fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add,
    rt_mul P hp, rt_mul Q hq]

private def polar (A : Matrix m n ℝ) : Matrix (m ⊕ n) (m ⊕ n) ℝ :=
  Matrix.fromBlocks 0 A Aᵀ 0

private def diagAbs (A : Matrix m n ℝ) : Matrix (m ⊕ n) (m ⊕ n) ℝ :=
  Matrix.fromBlocks (rt (A * Aᵀ)) 0 0 (rt (Aᵀ * A))

omit [Fintype m] [Fintype n] in
private theorem polar_sa (A : Matrix m n ℝ) : IsSelfAdjoint (polar A) := by
  rw [← Matrix.isHermitian_iff_isSelfAdjoint]
  unfold Matrix.IsHermitian polar
  rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.fromBlocks_transpose,
    Matrix.transpose_zero, Matrix.transpose_zero, Matrix.transpose_transpose]

private theorem polar_abs (A : Matrix m n ℝ) : CFC.abs (polar A) = diagAbs A := by
  rw [CFC.abs, (polar_sa A).star_eq]
  change rt (polar A * polar A) = diagAbs A
  simp only [polar, diagAbs, Matrix.fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero,
    zero_add, add_zero, diag_sqrt (gram_nn' A) (gram_nn A)]

theorem polar_comm (A : Matrix m n ℝ) : rt (A * Aᵀ) * A = A * rt (Aᵀ * A) := by
  have h := (CFC.commute_abs_self (polar A) (polar_sa A).isStarNormal).eq
  rw [polar_abs] at h
  unfold polar diagAbs at h
  rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply, Matrix.fromBlocks_inj] at h
  simpa only [Matrix.mul_zero, Matrix.zero_mul, zero_add, add_zero] using h.2.1

theorem cube_eq (A : Matrix m n ℝ) : cube A = phi (A * Aᵀ) := by
  unfold cube phi
  rw [Matrix.mul_assoc, ← polar_comm, Matrix.trace_mul_comm Aᵀ, Matrix.mul_assoc,
    Matrix.trace_mul_comm]

theorem cube_trans (A : Matrix m n ℝ) : cube Aᵀ = cube A := by
  rw [cube_eq A]
  unfold cube
  rw [Matrix.transpose_transpose]

omit [Fintype m] [Fintype n] [Fintype r] in
theorem tr_rows (A : Matrix m r ℝ) (B : Matrix n r ℝ) :
    (Matrix.fromRows A B)ᵀ = Matrix.fromCols Aᵀ Bᵀ := by
  ext i j
  cases j <;> rfl

theorem phi_add {P Q : Matrix n n ℝ} (hp : 0 ≤ P) (hq : 0 ≤ Q) :
    phi P + phi Q ≤ phi (P + Q) := by
  let A := Matrix.fromRows (rt P) (rt Q)
  let D := Matrix.fromBlocks P 0 0 Q
  have he : Aᵀ = Matrix.fromCols (rt P) (rt Q) := by
    unfold A
    rw [tr_rows]
    rw [trans_eq (rt_nn P), trans_eq (rt_nn Q)]
  have ht : phi D = phi P + phi Q := by
    unfold phi D
    simp only [diag_sqrt hp hq, Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul,
      zero_add, add_zero, tr_blocks]
  have hA : trace (A * Aᵀ * rt D) = phi P + phi Q := by
    rw [he]
    unfold A D phi
    simp only [diag_sqrt hp hq, Matrix.fromRows_mul_fromCols, Matrix.fromBlocks_multiply,
      Matrix.mul_zero, add_zero, zero_add, rt_mul P hp, rt_mul Q hq, tr_blocks]
  have ht' : phi (A * Aᵀ) = phi (P + Q) := by
    rw [← cube_eq, cube, he]
    unfold A
    rw [Matrix.fromCols_mul_fromRows, rt_mul P hp, rt_mul Q hq]
  have h := tr_young (gram_nn' A) (diag_nn hp hq)
  change 3 * trace (A * Aᵀ * rt D) ≤ 2 * phi (A * Aᵀ) + phi D at h
  rw [hA,ht',ht] at h
  linarith

theorem phi_sum {ι : Type} (S : Finset ι) (A : ι → Matrix n n ℝ)
    (h : ∀ i, 0 ≤ A i) : ∑ i ∈ S, phi (A i) ≤ phi (∑ i ∈ S, A i) := by
  induction S using Finset.induction_on with
  | empty => simp [phi]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (add_le_add le_rfl ih).trans (phi_add (h i) (Finset.sum_nonneg fun j _ => h j))

private theorem polar_meets (A : Matrix m n ℝ) :
    0 ≤ diagAbs A + polar A := by
  rw [← polar_abs, CFC.abs_add_self _ (polar_sa A), two_smul]
  exact add_nonneg (CFC.posPart_nonneg _) (CFC.posPart_nonneg _)

private theorem polar_bound (A : Matrix m n ℝ) (B : Matrix n r ℝ)
    (C : Matrix r m ℝ) :
    0 ≤ trace (rt (Aᵀ * A) * (B * Bᵀ)) + trace (rt (A * Aᵀ) * (Cᵀ * C)) +
      2 * trace (A * B * C) := by
  have h := mul_trace_nn (polar_meets A) (gram_nn' (Matrix.fromRows Cᵀ B))
  rw [tr_rows, Matrix.transpose_transpose, Matrix.fromRows_mul_fromCols,
    Matrix.add_mul, Matrix.trace_add] at h
  unfold diagAbs polar at h
  simp only [Matrix.fromBlocks_multiply, Matrix.zero_mul, zero_add, add_zero,
    tr_blocks] at h
  have he : trace (Aᵀ * (Cᵀ * Bᵀ)) = trace (A * B * C) := by
    rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, Matrix.transpose_transpose, Matrix.transpose_transpose,
      Matrix.trace_mul_cycle]
  rw [he, ← Matrix.mul_assoc A] at h
  linarith

theorem cube_amgm (A : Matrix m n ℝ) (B : Matrix n r ℝ) (C : Matrix r m ℝ) :
    3 * |trace (A * B * C)| ≤ cube A + cube B + cube C := by
  have h1 := polar_bound A B C
  have h2 := polar_bound A B (-C)
  simp only [Matrix.transpose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.trace_neg] at h2
  have ha := tr_young (gram_nn' B) (gram_nn A)
  have hb := tr_young (gram_nn C) (gram_nn' A)
  rw [Matrix.trace_mul_comm, ← cube_eq B] at ha
  rw [Matrix.trace_mul_comm, ← cube_eq A] at hb
  change 3 * trace (rt (Aᵀ * A) * (B * Bᵀ)) ≤ 2 * cube B + cube A at ha
  change 3 * trace (rt (A * Aᵀ) * (Cᵀ * C)) ≤ 2 * cube C + cube A at hb
  rcases le_total 0 (trace (A * B * C)) with h | h
  · rw [abs_of_nonneg h]
    linarith only [ha,hb,h2]
  · rw [abs_of_nonpos h]
    linarith only [ha,hb,h1]

theorem phi_zero {P : Matrix n n ℝ} (hp : 0 ≤ P) (h : phi P = 0) :
    P = 0 := by
  have hx := rt_nn P
  have hxx : P * rt P = rt P * rt P * rt P := by rw [rt_mul P hp]
  have hi : (P * rt P).PosSemidef := by
    have hh := (Matrix.nonneg_iff_posSemidef.mp hx).mul_mul_conjTranspose_same (rt P)
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial, trans_eq hx, ← hxx] at hh
  have he : P * rt P = 0 := hi.trace_eq_zero_iff.mp h
  have hmul : P * P = 0 := by
    have h' := congrArg (fun X => X * rt P) he
    simpa only [Matrix.mul_assoc, rt_mul P hp, Matrix.zero_mul] using h'
  have hs : rt (0 : Matrix n n ℝ) = P := rt_uniq hmul hp
  rw [← hs]
  exact CFC.sqrt_zero

theorem cube_zero {A : Matrix m n ℝ} (h : cube A = 0) : A = 0 := by
  have he := phi_zero (gram_nn A) h
  apply Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp
  rw [Matrix.conjTranspose_eq_transpose_of_trivial, he, Matrix.trace_zero]

private theorem scale_invert {t : ℝ} (ht : 0 < t) :
    ∃ x : ℝ, 0 < x ∧ x^3 * t = 1 := by
  refine ⟨(t⁻¹)^((↑(3:ℕ):ℝ)⁻¹), Real.rpow_pos_of_pos (inv_pos.mpr ht) _, ?_⟩
  rw [Real.rpow_inv_natCast_pow (inv_nonneg.mpr ht.le) (by decide), inv_mul_cancel₀ ht.ne']

theorem cube_triangle (A : Matrix m n ℝ) (B : Matrix n r ℝ) (C : Matrix r m ℝ) :
    |trace (A * B * C)| ^ 3 ≤ cube A * cube B * cube C := by
  rcases (cube_nn A).eq_or_lt with h | ha
  · rw [cube_zero h.symm]
    simp [cube, phi]
  rcases (cube_nn B).eq_or_lt with h | hb
  · rw [cube_zero h.symm]
    simp [cube, phi]
  rcases (cube_nn C).eq_or_lt with h | hc
  · rw [cube_zero h.symm]
    simp [cube, phi]
  obtain ⟨a,ha',ea⟩ := scale_invert ha
  obtain ⟨b,hb',eb⟩ := scale_invert hb
  obtain ⟨c,hc',ec⟩ := scale_invert hc
  have h := cube_amgm (a • A) (b • B) (c • C)
  rw [cube_smul A ha'.le, cube_smul B hb'.le, cube_smul C hc'.le, ea, eb, ec,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul,
    smul_eq_mul, abs_mul, abs_mul, abs_mul, abs_of_pos ha', abs_of_pos hb',
    abs_of_pos hc'] at h
  have hbnd : a*b*c*|trace (A * B * C)| ≤ 1 := by linarith
  apply le_of_mul_le_mul_left _ (show 0 < (a*b*c)^3 by positivity)
  rw [← mul_pow, show (a*b*c)^3 * (cube A * cube B * cube C) = 1 by
    calc
      _ = (a^3 * cube A) * (b^3 * cube B) * (c^3 * cube C) := by ring
      _ = 1 := by rw [ea,eb,ec]; norm_num]
  exact pow_le_one₀ (by positivity) hbnd

theorem tr_sq (A : Matrix m n ℝ) :
    trace (Aᵀ * A) = ∑ i, ∑ j, (A i j)^2 := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, sq]
  rw [Finset.sum_comm]

theorem tr_pair (A B : Matrix m n ℝ) :
    trace (Aᵀ * B) = ∑ i, ∑ j, A i j * B i j := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
  rw [Finset.sum_comm]

theorem tr_cs (A B : Matrix m n ℝ) :
    trace (Aᵀ * B)^2 ≤ trace (Aᵀ * A) * trace (Bᵀ * B) := by
  rw [tr_pair, tr_sq, tr_sq]
  simpa only [Fintype.sum_prod_type] using Finset.sum_mul_sq_le_sq_mul_sq
    Finset.univ (fun z : m × n => A z.1 z.2) (fun z => B z.1 z.2)

theorem tr_bound_aux (A : Matrix m n ℝ) :
    trace ((Aᵀ*A)ᵀ * (Aᵀ*A)) ≤ trace (Aᵀ*A)^2 := by
  rw [tr_sq, Matrix.trace, sq, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  simpa only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, sq] using
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun k => A k i) (fun k => A k j)

theorem cube_hs (A : Matrix m n ℝ) : (cube A)^2 ≤ trace (Aᵀ*A)^3 := by
  let P := Aᵀ*A
  have hp : 0 ≤ P := gram_nn A
  have h := tr_cs P (rt P)
  rw [trans_eq (rt_nn _), rt_mul P hp, trans_eq hp] at h
  change trace (P * rt P)^2 ≤ trace P^3
  have hl : trace (P*P) ≤ trace P^2 := by
    simpa only [trans_eq hp] using (show trace (Pᵀ*P) ≤ trace P ^ 2 from tr_bound_aux A)
  exact h.trans (by
    rw [pow_succ (n := 2)]
    exact mul_le_mul_of_nonneg_right hl (Matrix.nonneg_iff_posSemidef.mp hp).trace_nonneg)

/- Orthogonal tests need only a matrix Bessel inequality, so they may be
any subfamily of the sign functions used in the star argument. -/
variable {Ω I : Type} [Fintype Ω] [Fintype I]

theorem phi_bound (P : Prob Ω) (A : Ω → Matrix n n ℝ) (B : Matrix n n ℝ)
    (hA : ∀ x, 0 ≤ A x) (hB : 0 ≤ B)
    (h : 0 ≤ (∑ x, P.w x • A x) - B) :
    phi B ≤ P.avg (fun x => phi (A x)) := by
  have hs := mul_trace_nn h (rt_nn B)
  rw [Matrix.sub_mul, Matrix.trace_sub, Matrix.sum_mul, Matrix.trace_sum] at hs
  simp only [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul] at hs
  have ht : 3 * (∑ x, P.w x * trace (A x * rt B)) ≤
      2 * P.avg (fun x => phi (A x)) + phi B := by
    have hh : (∑ x, P.w x * (3 * trace (A x * rt B))) ≤
        ∑ x, P.w x * (2 * phi (A x) + phi B) :=
      Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
        (tr_young (hA x) hB) (P.nn x)
    unfold Prob.avg
    simpa only [mul_add, mul_left_comm _ (3:ℝ), mul_left_comm _ (2:ℝ),
      Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, P.total, one_mul] using hh
  change 0 ≤ (∑ x, P.w x * trace (A x * rt B)) - phi B at hs
  linarith only [hs,ht]

def coef (P : Prob Ω) (f : Ω → ℝ) (A : Ω → Matrix m n ℝ) : Matrix m n ℝ :=
  ∑ x, (P.w x * f x) • A x

omit [Fintype n] in
theorem bessel_one (P : Prob Ω) (f : Ω → ℝ) (A : Ω → Matrix m n ℝ)
    (hf : P.avg (fun x => f x * f x) = 1) :
    ∑ x, P.w x • ((A x - f x • coef P f A)ᵀ * (A x - f x • coef P f A)) =
      (∑ x, P.w x • ((A x)ᵀ * A x)) - (coef P f A)ᵀ * coef P f A := by
  let C := coef P f A
  have h1 : (∑ x, P.w x • (f x • ((A x)ᵀ * C))) = Cᵀ * C := by
    unfold C coef
    rw [Matrix.transpose_sum, Matrix.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by rw [Matrix.transpose_smul, Matrix.smul_mul, smul_smul]
  have h2 : (∑ x, P.w x • (f x • (Cᵀ * A x))) = Cᵀ * C := by
    rw [show Cᵀ * C = Cᵀ * ∑ x, (P.w x * f x) • A x from rfl, Matrix.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [Matrix.mul_smul, smul_smul]
  have h3 : (∑ x, P.w x • (f x • (f x • (Cᵀ * C)))) = Cᵀ * C := by
    unfold Prob.avg at hf
    simp only [smul_smul, ← Finset.sum_smul, hf, one_smul]
  change ∑ x, P.w x • ((A x - f x • C)ᵀ * (A x - f x • C)) =
      (∑ x, P.w x • ((A x)ᵀ * A x)) - Cᵀ * C
  simp only [Matrix.transpose_sub, Matrix.transpose_smul, Matrix.sub_mul, Matrix.mul_sub,
    Matrix.smul_mul, Matrix.mul_smul, smul_sub, Finset.sum_sub_distrib, h1, h2, h3]
  abel

omit [Fintype m] [Fintype n] in
theorem coef_residual (P : Prob Ω) (g f : Ω → ℝ) (A : Ω → Matrix m n ℝ)
    (hf : P.avg (fun x => g x * f x) = 0) :
    coef P g (fun x => A x - f x • coef P f A) = coef P g A := by
  unfold Prob.avg at hf
  unfold coef
  simp only [smul_sub, smul_smul, mul_assoc, Finset.sum_sub_distrib,
    ← Finset.sum_smul, hf, zero_smul, sub_zero]

omit [Fintype I] [Fintype n] in
theorem bessel [DecidableEq I] (P : Prob Ω) (f : I → Ω → ℝ)
    (ho : ∀ i j, P.avg (fun a => f i a * f j a) = if i = j then 1 else 0)
    (s : Finset I) (A : Ω → Matrix m n ℝ) :
    0 ≤ (∑ x, P.w x • ((A x)ᵀ * A x)) -
      ∑ i ∈ s, (coef P (f i) A)ᵀ * coef P (f i) A := by
  induction s using Finset.induction_on generalizing A with
  | empty =>
    rw [Finset.sum_empty, sub_zero]
    apply Matrix.PosSemidef.nonneg
    exact Matrix.posSemidef_sum _ fun x _ =>
      (Matrix.nonneg_iff_posSemidef.mp (gram_nn _)).smul (P.nn x)
  | @insert i s hi ih =>
    let D := fun x => A x - f i x • coef P (f i) A
    have he (j : I) (hj : j ∈ s) : coef P (f j) D = coef P (f j) A := by
      have hji : j ≠ i := fun h => hi (h ▸ hj)
      exact coef_residual P (f j) (f i) A (by rw [ho, ite_eq_right hji])
    have E : (∑ j ∈ s, (coef P (f j) D)ᵀ * coef P (f j) D) =
        ∑ j ∈ s, (coef P (f j) A)ᵀ * coef P (f j) A :=
      Finset.sum_congr rfl fun j hj => by rw [he j hj]
    have h := ih D
    rw [E] at h
    unfold D at h
    rw [bessel_one P (f i) A (by simp [ho])] at h
    rw [Finset.sum_insert hi, ← sub_sub]
    exact h

theorem phi_coeff [DecidableEq I] (P : Prob Ω) (f : I → Ω → ℝ)
    (ho : ∀ i j, P.avg (fun a => f i a * f j a) = if i = j then 1 else 0)
    (A : Ω → Matrix m n ℝ) :
    phi (∑ i, (coef P (f i) A)ᵀ * coef P (f i) A) ≤ P.avg (fun a => cube (A a)) := by
  exact phi_bound P (fun a => (A a)ᵀ * A a) _ (fun _ => gram_nn _)
    (Finset.sum_nonneg fun _ _ => gram_nn _) (bessel P f ho Finset.univ A)

def mat (u : m → ℝ) (v : n → ℝ) (W : m → n → ℝ) : Matrix m n ℝ :=
  Matrix.of fun i j => Real.sqrt (u i) * W i j * Real.sqrt (v j)

omit [Fintype m] [Fintype n] in
theorem mat_trans (u : m → ℝ) (v : n → ℝ) (W : m → n → ℝ) :
    (mat u v W)ᵀ = mat v u (fun i j => W j i) := by
  ext
  simp only [mat, Matrix.transpose_apply, Matrix.of_apply]
  ring

omit [Fintype m] [Fintype n] in
theorem mat_coef (u : m → ℝ) (v : n → ℝ) (P : Prob Ω) (f : Ω → ℝ)
    (W : Ω → m → n → ℝ) :
    mat u v (fun i j => P.avg (fun a => f a * W a i j)) =
      coef P f (fun a => mat u v (W a)) := by
  ext i j
  simp only [mat, coef, Prob.avg, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

omit [Fintype n] in
theorem mat_gram (u : m → ℝ) (v : n → ℝ) (hu : ∀ x, 0 ≤ u x)
    (W : m → n → ℝ) (j k : n) :
    ((mat u v W)ᵀ * mat u v W) j k =
      Real.sqrt (v j) * Real.sqrt (v k) * ∑ i, u i * W i j * W i k := by
  simp only [mat, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  calc
    _ = (Real.sqrt (v j) * Real.sqrt (v k)) * ((Real.sqrt (u i))^2 * W i j * W i k) := by ring
    _ = _ := by rw [Real.sq_sqrt (hu i)]

theorem mat_hs (u : m → ℝ) (v : n → ℝ) (hu : ∀ x, 0 ≤ u x) (hv : ∀ y, 0 ≤ v y)
    (W : m → n → ℝ) :
    trace ((mat u v W)ᵀ * mat u v W) = ∑ x, u x * ∑ y, v y * (W x y)^2 := by
  rw [tr_sq]
  simp only [mat, Matrix.of_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [mul_pow, mul_pow, Real.sq_sqrt (hu i), Real.sq_sqrt (hv j)]
  ring

theorem mat_triangle (u : m → ℝ) (v : n → ℝ) (w : r → ℝ)
    (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i) (hw : ∀ i, 0 ≤ w i)
    (A : m → n → ℝ) (B : n → r → ℝ) (C : r → m → ℝ) :
    trace (mat u v A * mat v w B * mat w u C) =
      ∑ i, u i * ∑ j, v j * ∑ k, w k * (A i j * B j k * C k i) := by
  simp only [mat, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.of_apply,
    Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  calc
    _ = Real.sqrt (u i)^2 * (Real.sqrt (v j)^2 *
      (Real.sqrt (w k)^2 * (A i j * B j k * C k i))) := by ring
    _ = _ := by rw [Real.sq_sqrt (hu i), Real.sq_sqrt (hv j), Real.sq_sqrt (hw k)]

/- Row tensors.  We use total inverses only in a product with the same
square-root weight. In particular no entry of a zero-mass fiber is divided
out of an inequality. -/
def rowSquare (s : m → ℝ) (A : Matrix m r ℝ) : Matrix m (r × r) ℝ :=
  Matrix.of fun i j => s i * (A i j.1 * A i j.2)

omit [Fintype m] [Fintype n] in
theorem rowSquare_pair (s : m → ℝ) (t : n → ℝ)
    (A : Matrix m r ℝ) (B : Matrix n r ℝ) (i : m) (j : n) :
    (rowSquare s A * (rowSquare t B)ᵀ) i j = s i * t j * ((A * Bᵀ) i j)^2 := by
  simp only [rowSquare, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
    Fintype.sum_prod_type, sq, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring

def halfMat (v : n → ℝ) (W : m → n → ℝ) : Matrix m n ℝ :=
  Matrix.of fun i j => W i j * Real.sqrt (v j)

def rowLift (u : m → ℝ) (v : n → ℝ) (W : m → n → ℝ) : Matrix m (n × n) ℝ :=
  rowSquare (fun i => Real.sqrt (u i)) (halfMat v W)

omit [Fintype m] [Fintype n] in
theorem rowLift_mat (u : m → ℝ) (v : n → ℝ) (hv : ∀ j, 0 ≤ v j) (W : m → n → ℝ) :
    rowLift u v W = mat u (fun z : n × n => v z.1 * v z.2)
      (fun i z => W i z.1 * W i z.2) := by
  ext i z
  simp only [rowLift, mat, halfMat, rowSquare, Matrix.of_apply, Real.sqrt_mul (hv _)]
  ring

omit [Fintype n] in
theorem halfMat_pair (u : m → ℝ) (W : m → n → ℝ) (hu : ∀ i, 0 ≤ u i) (j k : n) :
    let X := halfMat u (fun j i => W i j)
    (X * Xᵀ) j k = ∑ i, u i * W i j * W i k := by
  simp only [halfMat, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  calc
    _ = (Real.sqrt (u i))^2 * W i j * W i k := by ring
    _ = _ := by rw [Real.sq_sqrt (hu i)]

def colLift (v : n → ℝ) (Y : Matrix n n ℝ) : Matrix n (n × n) ℝ :=
  rowSquare (fun j => (Real.sqrt (v j))⁻¹) Y

private lemma clear_scale (a b x : ℝ) :
    a⁻¹ * b⁻¹ * (a*b*x)^2 = a*b*x^2 := by
  by_cases ha : a = 0
  · simp [ha]
  by_cases hb : b = 0
  · simp [hb]
  field_simp

theorem colLift_eq (u : m → ℝ) (v : n → ℝ) (hu : ∀ i, 0 ≤ u i)
    (W : m → n → ℝ) :
    let A := mat u v W
    let V := colLift v (rt (Aᵀ * A))
    let R := rowLift v u (fun j i => W i j)
    V * Vᵀ = R * Rᵀ := by
  intro A V R
  ext j k
  unfold V R colLift rowLift
  rw [rowSquare_pair, rowSquare_pair, trans_eq (rt_nn _), rt_mul _ (gram_nn _),
    halfMat_pair u W hu]
  unfold A
  rw [mat_gram u v hu, clear_scale]

omit [Fintype m] in
theorem mat_half (u : m → ℝ) (v : n → ℝ) (W : m → n → ℝ)
    (Y : Matrix n n ℝ) (i : m) (j : n) :
    (mat u v W * Y) i j = Real.sqrt (u i) * (halfMat v W * Y) i j := by
  simp only [mat, halfMat, Matrix.mul_apply, Matrix.of_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

private theorem scalar_aux {a b w : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hw : 0 ≤ w) (s : ℝ) :
    let x := Real.sqrt a * w * Real.sqrt b
    let y := Real.sqrt a * s
    let z := Real.sqrt a * (Real.sqrt b)⁻¹ * s^2
    0 ≤ x * z ∧ (x * y)^2 ≤ (a * (b * w)) * (x * z) := by
  intro x y z
  constructor
  · unfold x z
    positivity
  · by_cases e : b = 0
    · simp [x,e]
    have eb : Real.sqrt b ≠ 0 := (Real.sqrt_pos.mpr (lt_of_le_of_ne hb (Ne.symm e))).ne'
    have hz : x*z = a*w*s^2 := by
      unfold x z
      calc
        _ = Real.sqrt a ^ 2 * w * s^2 := by field_simp
        _ = _ := by rw [Real.sq_sqrt ha]
    rw [hz]
    unfold x y
    rw [mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt ha, Real.sq_sqrt hb]
    exact le_of_eq (by ring)

theorem bound_double_aux (u : m → ℝ) (v : n → ℝ)
    (hu : ∀ i, 0 ≤ u i) (hv : ∀ j, 0 ≤ v j) (W : m → n → ℝ) (hw : ∀ i j, 0 ≤ W i j) :
    let A := mat u v W
    let Y := rt (Aᵀ * A)
    let U := rowLift u v W
    let V := colLift v Y
    cube A ^ 2 ≤ (∑ x, u x * ∑ y, v y * W x y) * trace (Aᵀ * U * Vᵀ) := by
  intro A Y U V
  let b := fun z : m × n => u z.1 * (v z.2 * W z.1 z.2)
  let c := fun z : m × n => A z.1 z.2 * (U * Vᵀ) z.1 z.2
  let d := fun z : m × n => A z.1 z.2 * (A * Y) z.1 z.2
  have h (z : m × n) : 0 ≤ c z ∧ (d z)^2 ≤ b z * c z := by
    rcases z with ⟨i,j⟩
    change 0 ≤ A i j * (U * Vᵀ) i j ∧
      (A i j * (A * Y) i j)^2 ≤ u i * (v j * W i j) * (A i j * (U * Vᵀ) i j)
    have hy : Yᵀ = Y := trans_eq (rt_nn _)
    unfold U V rowLift colLift A
    rw [rowSquare_pair, hy, mat_half]
    exact scalar_aux (hu i) (hv j) (hw i j) _
  have hb : 0 ≤ b := fun z => mul_nonneg (hu _) (mul_nonneg (hv _) (hw _ _))
  have hs := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (r := d) (f := b) (g := c)
    Finset.univ (fun z _ => hb z) (fun z _ => (h z).1) (fun z _ => (h z).2)
  have he : cube A = trace (Aᵀ * (A * Y)) := by
    rw [← Matrix.mul_assoc]
    rfl
  rw [he, Matrix.mul_assoc Aᵀ U, tr_pair, tr_pair]
  simpa only [b,c,d,Fintype.sum_prod_type, Finset.mul_sum] using hs

theorem bound_double (u : m → ℝ) (v : n → ℝ)
    (hu : ∀ i, 0 ≤ u i) (hv : ∀ j, 0 ≤ v j) (W : m → n → ℝ) (hw : ∀ i j, 0 ≤ W i j) :
    cube (mat u v W)^5 ≤ (∑ x, u x * ∑ y, v y * W x y)^3 *
      cube (rowLift u v W) * cube (rowLift v u (fun j i => W i j)) := by
  let A := mat u v W
  let U := rowLift u v W
  let V := colLift v (rt (Aᵀ * A))
  let R := rowLift v u (fun j i => W i j)
  let b := ∑ x, u x * ∑ y, v y * W x y
  have hb : 0 ≤ b := Finset.sum_nonneg fun x _ =>
    mul_nonneg (hu x) (Finset.sum_nonneg fun y _ => mul_nonneg (hv _) (hw _ _))
  have hV : cube V = cube R := by
    rw [cube_eq, cube_eq R, show V*Vᵀ = R*Rᵀ from colLift_eq u v hu W]
  have h₁ : cube A ^ 2 ≤ b * trace (Aᵀ * U * Vᵀ) := bound_double_aux u v hu hv W hw
  have h₂ : |trace (Aᵀ * U * Vᵀ)| ^ 3 ≤ cube A * cube U * cube R := by
    simpa only [cube_trans, hV] using cube_triangle Aᵀ U Vᵀ
  change cube A^5 ≤ b^3 * cube U * cube R
  rcases (cube_nn A).eq_or_lt with h | h
  · rw [← h, zero_pow (by decide : 5 ≠ 0)]
    exact mul_nonneg (mul_nonneg (pow_nonneg hb _) (cube_nn U)) (cube_nn R)
  apply le_of_mul_le_mul_left _ h
  calc
    _ = (cube A ^ 2) ^ 3 := by ring
    _ ≤ (b * |trace (Aᵀ * U * Vᵀ)|) ^ 3 :=
      pow_le_pow_left₀ (sq_nonneg _) (h₁.trans (mul_le_mul_of_nonneg_left (le_abs_self _) hb)) _
    _ ≤ b^3 * (cube A * cube U * cube R) := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left h₂ (pow_nonneg hb _)
    _ = cube A * (b^3 * cube U * cube R) := by ring

private theorem geo_three (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    x^1 * y * z ≤ (((1 : ℕ):ℝ) * x + y + z)^3 / ((↑(3:ℕ):ℝ)^3) := by
  norm_num
  let t := (y+z)/2
  have ht : 0 ≤ t := by unfold t; positivity
  have h : y*z ≤ t^2 := by unfold t; nlinarith [sq_nonneg (y-z)]
  have he : (x+y+z)^3 - 27*x*t^2 = (x-t)^2 * (x + 8*t) := by unfold t; ring
  linarith only [mul_le_mul_of_nonneg_left h hx, he,
    mul_nonneg (sq_nonneg (x-t)) (show 0 ≤ x + 8*t by positivity)]

private theorem geo_five (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    x^3 * y * z ≤ (((3 : ℕ):ℝ) * x + y + z)^5 / ((↑(5:ℕ):ℝ)^5) := by
  norm_num
  let t := (y+z)/2
  have ht : 0 ≤ t := by unfold t; positivity
  have h : y*z ≤ t^2 := by unfold t; nlinarith [sq_nonneg (y-z)]
  let d := 243*x^3 + 1296*x^2*t + 304*x*t^2 + 32*t^3
  have he : (3*x+y+z)^5 - 3125*x^3*t^2 = (x-t)^2 * d := by unfold d t; ring
  linarith only [mul_le_mul_of_nonneg_left h (pow_nonneg hx 3), he,
    mul_nonneg (sq_nonneg (x-t)) (show 0 ≤ d by unfold d; positivity)]

private theorem scaled_le (k n : ℕ) (hn : n ≠ 0)
    (geom : ∀ x y z : ℝ, 0 ≤ x → 0 ≤ y → 0 ≤ z →
      x^k * y * z ≤ ((k:ℝ) * x + y + z)^n / ((n:ℝ)^n))
    {x y z a b c d t : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (ht : 0 ≤ t)
    (he : t^n = a^k*b*c) (h : d^n ≤ x^k*y*z) :
    d ≤ t * (((k:ℝ) * (x/a) + y/b + z/c) / n) := by
  have hi := geom (x/a) (y/b) (z/c) (by positivity) (by positivity) (by positivity)
  rw [← div_pow] at hi
  apply le_of_pow_le_pow_left₀ hn (by positivity)
  rw [mul_pow, he]
  refine h.trans ?_
  have hh := mul_le_mul_of_nonneg_left hi (show 0 ≤ a^k*b*c by positivity)
  refine le_trans (le_of_eq ?_) hh
  rw [div_pow]
  field_simp

theorem discrete_holder (k n : ℕ) (hk : k ≠ 0) (hn : n = k + 2)
    (geom : ∀ x y z : ℝ, 0 ≤ x → 0 ≤ y → 0 ≤ z →
      x^k * y * z ≤ ((k:ℝ) * x + y + z)^n / ((n:ℝ)^n))
    (f m a b : Ω → ℝ)
    (hf : ∀ x, 0 ≤ f x) (hm : ∀ x, 0 ≤ m x)
    (ha : ∀ x, 0 ≤ a x) (hb : ∀ x, 0 ≤ b x)
    (h : ∀ x, (f x)^n ≤ (m x)^k * a x * b x) :
    (∑ x, f x)^n ≤ (∑ x, m x)^k * (∑ x, a x) * (∑ x, b x) := by
  let M := ∑ x, m x
  let A := ∑ x, a x
  let B := ∑ x, b x
  have hn' : n ≠ 0 := by omega
  have hm0 : 0 ≤ M := Finset.sum_nonneg fun x _ => hm x
  have ha0 : 0 ≤ A := Finset.sum_nonneg fun x _ => ha x
  have hb0 : 0 ≤ B := Finset.sum_nonneg fun x _ => hb x
  rcases (show 0 ≤ M^k*A*B by positivity).eq_or_lt with hzero | hpos
  · have hz (x : Ω) : f x = 0 := by
      have hmx : m x ≤ M := Finset.single_le_sum (fun y _ => hm y) (Finset.mem_univ x)
      have hax : a x ≤ A := Finset.single_le_sum (fun y _ => ha y) (Finset.mem_univ x)
      have hbx : b x ≤ B := Finset.single_le_sum (fun y _ => hb y) (Finset.mem_univ x)
      have h0 : (f x)^n ≤ 0 := (h x).trans (le_trans
        (mul_le_mul (mul_le_mul (pow_le_pow_left₀ (hm x) hmx _) hax (ha x) (pow_nonneg hm0 _))
          hbx (hb x) (mul_nonneg (pow_nonneg hm0 _) ha0)) hzero.ge)
      exact (le_of_pow_le_pow_left₀ hn' le_rfl (by rw [zero_pow hn']; exact h0)).antisymm (hf x)
    change (∑ x, f x)^n ≤ M^k*A*B
    simp only [hz, Finset.sum_const_zero, zero_pow hn', ← hzero, le_refl]
  have hM : 0 < M := hm0.lt_of_ne (by intro e; rw [← e, zero_pow hk, zero_mul, zero_mul] at hpos; exact hpos.false)
  have hA : 0 < A := ha0.lt_of_ne (by intro e; rw [← e, mul_zero, zero_mul] at hpos; exact hpos.false)
  have hB : 0 < B := hb0.lt_of_ne (by intro e; rw [← e, mul_zero] at hpos; exact hpos.false)
  let t := (M^k*A*B)^((n:ℝ)⁻¹)
  have ht : 0 ≤ t := Real.rpow_nonneg hpos.le _
  have et : t^n = M^k*A*B := Real.rpow_inv_natCast_pow hpos.le hn'
  have hs : (∑ x, f x) ≤ t := by
    refine le_trans (Finset.sum_le_sum (s := Finset.univ) fun x _ =>
      scaled_le k n hn' geom (hm x) (ha x) (hb x) hM hA hB ht et (h x)) ?_
    rw [← Finset.mul_sum, ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.sum_div, ← Finset.sum_div, ← Finset.sum_div]
    change t * (((k:ℝ) * (M/M) + A/A + B/B) / n) ≤ t
    rw [div_self hM.ne', div_self hA.ne', div_self hB.ne', mul_one,
      show (k:ℝ)+1+1 = n by rw [hn]; push_cast; ring,
      div_self (by exact_mod_cast hn'), mul_one]
  exact (pow_le_pow_left₀ (Finset.sum_nonneg fun x _ => hf x) hs n).trans_eq et

/- Descend dyadic sizes with a factor 9/4 in the slack. Since
(9/8)^6 ≥ 2, both cutoffs in the cap estimates have fixed degree. -/
def js (M i : ℕ) := M*2^i
def slack (θ : ℝ) (i : ℕ) := θ/20 * (9/4)^i

theorem js_succ (M i : ℕ) : js M (i+1) = 2 * js M i := by
  unfold js
  rw [pow_succ]
  ring

theorem slack_succ (θ : ℝ) (i : ℕ) : slack θ (i+1) = 9/4 * slack θ i := by
  unfold slack
  rw [pow_succ]
  ring

theorem thresh {M i : ℕ} (hM : 1 ≤ M) {θ D : ℝ} (ht : 0 < θ) (ht' : θ ≤ 1)
    (hD : 1 ≤ D) (h : (160 * (M:ℝ) * D / θ)^7 < (js M i : ℝ)) :
    8 * (js M i : ℝ) * D ≤ slack θ i := by
  have hm : 1 ≤ (M:ℝ) := by exact_mod_cast hM
  let b := 160*(M:ℝ)*D/θ
  have hh : (M:ℝ) ≤ b := by
    unfold b
    rw [le_div_iff₀ ht]
    nlinarith
  have hb : 0 < b := by linarith
  have hi : (js M i : ℝ) = (M:ℝ)*2^i := by simp only [js, Nat.cast_mul, Nat.cast_pow,
    Nat.cast_ofNat]
  have hb6 : b^6 ≤ (2:ℝ)^i := by
    have h' : b^7 < (M:ℝ)*2^i := h.trans_eq hi
    rw [pow_succ, mul_comm (b^6)] at h'
    exact le_of_mul_le_mul_left (h'.le.trans (mul_le_mul_of_nonneg_right hh (by positivity))) hb
  have hbi : b ≤ (9/8:ℝ)^i := by
    apply le_of_pow_le_pow_left₀ (n := 6) (by decide) (by positivity)
    rw [← pow_mul, Nat.mul_comm, pow_mul]
    exact hb6.trans (pow_le_pow_left₀ (by norm_num) (by norm_num) i)
  have ha : 160*(M:ℝ)*D ≤ (9/8:ℝ)^i * θ := (div_le_iff₀ ht).mp hbi
  rw [hi, slack, show (9/4:ℝ) = (9/8)*2 by norm_num, mul_pow]
  linarith only [mul_le_mul_of_nonneg_right ha (by positivity : (0:ℝ) ≤ 2^i)]

theorem rec_step {δ j a m t u v : ℝ} (ha : 0 ≤ a) (hm : 0 ≤ m) (hu : 0 ≤ u)
    (hv : 0 ≤ v) (h : t^5 ≤ m^3 * u * v) (h1 : m ≤ Real.exp (δ*j + a))
    (h2 : u ≤ Real.exp (3*δ*(2*j) + 20*(9/4 * a)))
    (h3 : v ≤ Real.exp (3*δ*(2*j) + 20*(9/4 * a))) :
    t ≤ Real.exp (3*δ*j + 20*a) := by
  apply le_of_pow_le_pow_left₀ (n := 5) (by decide) (Real.exp_pos _).le
  have h4 := mul_le_mul (mul_le_mul (pow_le_pow_left₀ hm h1 3) h2 hu
    (by positivity)) h3 hv (by positivity)
  refine h.trans (h4.trans ?_)
  rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add, ← Real.exp_nat_mul,
    Real.exp_le_exp]
  norm_num
  linarith

end SchattenAux

open SchattenAux

section
variable {α β γ Ω I : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype Ω] [Fintype I] [DecidableEq I]

def Sch (u : α → ℝ) (v : β → ℝ) (W : α → β → ℝ) : ℝ := by
  exact cube (mat u v W)

theorem sch_nn (u : α → ℝ) (v : β → ℝ) (W : α → β → ℝ) :
    0 ≤ Sch u v W := by
  exact cube_nn _

theorem sch_transpose (u : α → ℝ) (v : β → ℝ) (W : α → β → ℝ) :
    Sch u v W = Sch v u (fun y x => W x y) := by
  unfold Sch
  rw [← mat_trans u v W, cube_trans]

theorem sch_gram (u : α → ℝ) (u' : γ → ℝ) (v : β → ℝ)
    (hu : ∀ x, 0 ≤ u x) (hu' : ∀ x, 0 ≤ u' x)
    (W : α → β → ℝ) (W' : γ → β → ℝ)
    (h : ∀ y z, (∑ x, u x * W x y * W x z) = ∑ x, u' x * W' x y * W' x z) :
    Sch u v W = Sch u' v W' := by
  have he : (mat u v W)ᵀ * mat u v W = (mat u' v W')ᵀ * mat u' v W' := by
    ext y z
    rw [mat_gram u v hu, mat_gram u' v hu', h y z]
  unfold Sch cube
  rw [he]

theorem sch_hs (u : α → ℝ) (v : β → ℝ)
    (hu : ∀ x, 0 ≤ u x) (hv : ∀ y, 0 ≤ v y)
    (W : α → β → ℝ) :
    (Sch u v W)^2 ≤ (∑ x, u x * ∑ y, v y * (W x y)^2)^3 := by
  rw [← mat_hs u v hu hv W]
  exact cube_hs _

theorem sch_triangle (u : α → ℝ) (v : β → ℝ) (w : γ → ℝ)
    (hu : ∀ x, 0 ≤ u x) (hv : ∀ y, 0 ≤ v y) (hw : ∀ z, 0 ≤ w z)
    (A : α → β → ℝ) (B : β → γ → ℝ) (C : γ → α → ℝ) :
    |∑ x, u x * ∑ y, v y * ∑ z, w z * (A x y * B y z * C z x)|^3 ≤
      Sch u v A * Sch v w B * Sch w u C := by
  rw [← mat_triangle u v w hu hv hw A B C]
  exact cube_triangle _ _ _

theorem sch_double (u : α → ℝ) (v : β → ℝ)
    (hu : ∀ x, 0 ≤ u x) (hv : ∀ y, 0 ≤ v y)
    (W : α → β → ℝ) (hW : ∀ x y, 0 ≤ W x y) :
    (Sch u v W)^5 ≤ (∑ x, u x * ∑ y, v y * W x y)^3 *
      Sch u (fun z : β × β => v z.1 * v z.2) (fun x z => W x z.1 * W x z.2) *
      Sch v (fun z : α × α => u z.1 * u z.2) (fun y z => W z.1 y * W z.2 y) := by
  have h := bound_double u v hu hv W hW
  rw [rowLift_mat u v hv, rowLift_mat v u hu] at h
  exact h

theorem sch_coeff (u : α → ℝ) (v : β → ℝ) (P : Prob Ω)
    (χ : I → Ω → ℝ) (W : Ω → α → β → ℝ)
    (ho : ∀ i j, P.avg (fun a => χ i a * χ j a) = if i = j then 1 else 0) :
    (∑ i, Sch u v (fun x y => P.avg (fun a => χ i a * W a x y))) ≤
      P.avg (fun a => Sch u v (W a)) := by
  let A := fun a => mat u v (W a)
  have he : (∑ i, cube (coef P (χ i) A)) ≤ P.avg (fun a => cube (A a)) :=
    (phi_sum _ (fun i => (coef P (χ i) A)ᵀ * coef P (χ i) A)
      (fun _ => gram_nn _)).trans (phi_coeff P χ ho A)
  unfold Sch
  simpa only [mat_coef, A] using he

theorem sch_coeff_same (u : α → ℝ) (v : β → ℝ) (hu : ∀ x, 0 ≤ u x) (P : Prob Ω)
    (χ : I → Ω → ℝ) (W : Ω → α → β → ℝ)
    (ho : ∀ i j, P.avg (fun a => χ i a * χ j a) = if i = j then 1 else 0)
    (U : α → β → ℝ)
    (h : ∀ i y z,
      (∑ x, u x * P.avg (fun a => χ i a * W a x y) * P.avg (fun a => χ i a * W a x z)) =
        ∑ x, u x * U x y * U x z) :
    (Fintype.card I : ℝ) * Real.sqrt (Fintype.card I) * Sch u v U ≤
      P.avg (fun a => Sch u v (W a)) := by
  let A := fun a => mat u v (W a)
  let G := (mat u v U)ᵀ * mat u v U
  have he (i : I) : (coef P (χ i) A)ᵀ * coef P (χ i) A = G := by
    unfold A G
    rw [← mat_coef]
    ext y z
    rw [mat_gram u v hu, mat_gram u v hu U, h i y z]
  have ht := phi_coeff P χ ho A
  simp only [he, Finset.sum_const, Finset.card_univ] at ht
  rw [← Nat.cast_smul_eq_nsmul ℝ (Fintype.card I) G,
    phi_smul (gram_nn _) (Nat.cast_nonneg _)] at ht
  exact ht

theorem sch_outer_three (f a b c : Ω → ℝ)
    (ha : ∀ x, 0 ≤ a x) (hb : ∀ x, 0 ≤ b x) (hc : ∀ x, 0 ≤ c x)
    (h : ∀ x, |f x|^3 ≤ a x * b x * c x) :
    |∑ x, f x|^3 ≤ (∑ x, a x) * (∑ x, b x) * (∑ x, c x) := by
  have t := discrete_holder 1 3 (by decide) rfl geo_three (fun x => |f x|) a b c
    (fun _ => abs_nonneg _) ha hb hc (by simpa only [pow_one] using h)
  rw [pow_one] at t
  exact (pow_le_pow_left₀ (abs_nonneg _) (Finset.abs_sum_le_sum_abs _ _) 3).trans t

theorem sch_outer_five (f m a b : Ω → ℝ)
    (hf : ∀ x, 0 ≤ f x) (hm : ∀ x, 0 ≤ m x)
    (ha : ∀ x, 0 ≤ a x) (hb : ∀ x, 0 ≤ b x)
    (h : ∀ x, (f x)^5 ≤ (m x)^3 * a x * b x) :
    (∑ x, f x)^5 ≤ (∑ x, m x)^3 * (∑ x, a x) * (∑ x, b x) := by
  exact discrete_holder 3 5 (by decide) rfl geo_five f m a b hf hm ha hb h

theorem sch_tav (Good : ℕ → ℝ → ℝ → Prop)
    (M : ℕ) (hM : 1 ≤ M)
    (δ D L θ : ℝ) (hd : 0 ≤ δ) (hD : 1 ≤ D) (hL : 1 ≤ L)
    (ht : 0 < θ) (ht' : θ ≤ 1)
    (cap : ∀ j m T, Good j m T → 0 ≤ m ∧ 0 ≤ T ∧ T ≤ Real.exp (7 * j * (D + L)))
    (first : ∀ j m T, Good j m T →
      (j:ℝ) ≤ (160 * M * D / θ)^7 → m ≤ Real.exp (δ * j + θ/40))
    (second : ∀ j m T, Good j m T →
      (j:ℝ) ≤ (160 * M * (D + L) / θ)^7 → m ≤ Real.exp (δ * j + j * D + θ/40))
    (step : ∀ j m T, Good j m T →
      ∃ m₁ T₁ m₂ T₂ : ℝ, Good (2*j) m₁ T₁ ∧ Good (2*j) m₂ T₂ ∧
        T^5 ≤ m^3 * T₁ * T₂)
    {m T : ℝ} (h : Good M m T) :
    T ≤ Real.exp (3 * δ * M + θ) := by
  let capN := (160 * (M:ℝ) * (D+L) / θ)^7
  have hdl : 1 ≤ D+L := by linarith
  have hlarge (i : ℕ) (hi : capN < (js M i : ℝ)) (m T : ℝ) (hg : Good (js M i) m T) :
      T ≤ Real.exp (3 * δ * js M i + 20 * slack θ i) := by
    refine (cap _ _ _ hg).2.2.trans (Real.exp_le_exp.mpr ?_)
    have ht0 := thresh hM ht ht' hdl hi
    have hs : 0 ≤ slack θ i := by unfold slack; positivity
    linarith only [ht0, hs, mul_nonneg hd (Nat.cast_nonneg (α := ℝ) (js M i))]
  have hcost (i : ℕ) (hi : (js M i : ℝ) ≤ capN) (m T : ℝ) (hg : Good (js M i) m T) :
      m ≤ Real.exp (δ * js M i + slack θ i) := by
    have ha : θ/20 ≤ slack θ i := by
      unfold slack
      exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num))
    rcases le_or_gt (js M i : ℝ) ((160 * M * D / θ)^7) with h1 | h1
    · exact (first _ _ _ hg h1).trans (Real.exp_le_exp.mpr (by linarith))
    · have hb := thresh hM ht ht' hD h1
      exact (second _ _ _ hg hi).trans (Real.exp_le_exp.mpr (by linarith))
  let Pred := fun i => ∀ m T, Good (js M i) m T →
    T ≤ Real.exp (3 * δ * js M i + 20 * slack θ i)
  obtain ⟨N,hN⟩ := pow_unbounded_of_one_lt capN (by norm_num : (1:ℝ) < 2)
  have hiN : capN < (js M N : ℝ) := by
    simp only [js, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    exact hN.trans_le (le_mul_of_one_le_left (by positivity)
      (by exact_mod_cast hM : (1:ℝ) ≤ M))
  have h0 : Pred 0 := by
    refine Nat.decreasingInduction' (motive := Pred) ?_ (Nat.zero_le N) (hlarge N hiN)
    intro i _ _ ih m' T' hg
    rcases le_or_gt (js M i : ℝ) capN with hi | hi
    · obtain ⟨m₁,T₁,m₂,T₂,h₁,h₂,e⟩ := step _ _ _ hg
      refine rec_step (by unfold slack; positivity) (cap _ _ _ hg).1 (cap _ _ _ h₁).2.1
        (cap _ _ _ h₂).2.1 e (hcost i hi m' T' hg) ?_ ?_
      · have h' := ih m₁ T₁ (by rw [js_succ]; exact h₁)
        simpa only [js_succ, slack_succ, Nat.cast_mul, Nat.cast_ofNat] using h'
      · have h' := ih m₂ T₂ (by rw [js_succ]; exact h₂)
        simpa only [js_succ, slack_succ, Nat.cast_mul, Nat.cast_ofNat] using h'
    · exact hlarge i hi m' T' hg
  have hz : js M 0 = M := by simp [js]
  have he := h0 m T (by rwa [hz])
  rw [hz, show 20 * slack θ 0 = θ by simp [slack]; ring] at he
  exact he
end

end R3

end

/-! A balanced three-way partition and the geometric bound for the recursion
on the number of leaves in the argument of Hexagon 2612.02598v2, section 2.3. -/
noncomputable section
open scoped Classical
open Finset Filter
namespace R3.Count

variable {I : Type} [DecidableEq I] {s A B C : Finset I}

def SplitThree (s A B C : Finset I) : Prop :=
  A ∪ B ∪ C = s ∧ Disjoint A B ∧ Disjoint A C ∧ Disjoint B C ∧
  5*(A ∪ B).card ≤ 4*s.card ∧ 5*(A ∪ C).card ≤ 4*s.card ∧ 5*(B ∪ C).card ≤ 4*s.card

theorem split_three (s : Finset I) (hs : 3 ≤ s.card) :
    ∃ A B C, SplitThree s A B C := by
  let k := (s.card+4)/5
  have h₁ : 3*k ≤ s.card := by unfold k; omega
  have h₂ : s.card ≤ 5*k := by unfold k; omega
  obtain ⟨u,hu,hcu⟩ := exists_subset_card_eq (show k ≤ s.card by omega)
  obtain ⟨v,hv,hcv⟩ := exists_subset_card_eq
    (show k ≤ (s \ u).card by rw [card_sdiff_of_subset hu]; omega)
  have hv' : v ⊆ s := hv.trans sdiff_subset
  have hd : Disjoint u v := disjoint_sdiff.mono_right hv
  have hsub : u ∪ v ⊆ s := union_subset hu hv'
  let w := s \ (u ∪ v)
  have hd' : Disjoint (u ∪ v) w := disjoint_sdiff
  have hdu : Disjoint u w := hd'.mono_left subset_union_left
  have hdv : Disjoint v w := hd'.mono_left subset_union_right
  have hcw : w.card = s.card-(u.card+v.card) := by
    rw [card_sdiff_of_subset hsub,card_union_of_disjoint hd]
  refine ⟨u,v,w,union_sdiff_of_subset hsub,hd,hdu,hdv,?_⟩
  rw [card_union_of_disjoint hd,card_union_of_disjoint hdu,card_union_of_disjoint hdv]
  omega

theorem SplitThree.swap (h : SplitThree s A B C) : SplitThree s B A C := by
  rcases h with ⟨h,hab,hac,hbc,ha,hb,hc⟩
  exact ⟨by rwa [union_comm B A], hab.symm,hbc,hac, by rwa [union_comm B A],hc,hb⟩

theorem SplitThree.rot (h : SplitThree s A B C) : SplitThree s B C A := by
  rcases h with ⟨h,hab,hac,hbc,ha,hb,hc⟩
  exact ⟨by rw [union_comm _ A,← union_assoc]; exact h,
    hbc,hab.symm,hac.symm,hc, by rwa [union_comm B A], by rwa [union_comm C A]⟩

theorem SplitThree.swapTail (h : SplitThree s A B C) : SplitThree s A C B :=
  h.swap.rot

private lemma contraction {t n : ℕ} (ht : 3 ≤ t) (hn : 5*n ≤ 4*t) :
    (10:ℝ)^22 * (10 * max (1:ℝ) n)^300 ≤ (10 * max (1:ℝ) t)^300 := by
  have ht' : (3:ℝ) ≤ t := by exact_mod_cast ht
  have hn' : (5:ℝ)*n ≤ 4*t := by exact_mod_cast hn
  have he : max (1:ℝ) n ≤ (4/5) * (max (1:ℝ) t) := by
    apply max_le <;> linarith [le_max_right (1:ℝ) (t:ℝ)]
  have hcoef : (10:ℝ)^22 * (4/5)^300 ≤ 1 := by
    have hs : (10:ℝ) * (4/5)^12 ≤ 1 := by norm_num
    have hb := pow_le_pow_left₀ (show 0 ≤ (10:ℝ) * (4/5)^12 by positivity) hs 25
    rw [mul_pow, ← pow_mul, one_pow] at hb
    exact le_trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 10) (by decide : 22 ≤ (25:ℕ)))
      (by positivity)) hb
  calc
    _ ≤ (10:ℝ)^22 * ((4/5)*(10*max (1:ℝ) t))^300 := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact pow_le_pow_left₀ (by positivity) (by linarith) _
    _ = ((10:ℝ)^22 * (4/5)^300) * (10*max (1:ℝ) t)^300 := by rw [mul_pow, mul_assoc]
    _ ≤ _ := mul_le_of_le_one_left (by positivity) hcoef

theorem shrink_bound {b : ℝ} (hb : 0 ≤ b) (P : ℕ → ℝ → Prop)
    (step : ∀ t x, 0 ≤ x → P t x → x ≤ 10^22*b ∨
      (3 ≤ t ∧ ∃ n y, 5*n ≤ 4*t ∧ n < t ∧ P n y ∧ x ≤ 10^22*max b y))
    {t : ℕ} {x : ℝ} (hx : P t x) : x ≤ b*(10*max (1:ℝ) t)^300 := by
  induction t using Nat.strong_induction_on generalizing x with
  | ind t ih =>
    have hpow (n : ℕ) : (10:ℝ)^22 ≤ (10*max (1:ℝ) n)^300 :=
      (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 10) (by decide : 22 ≤ (300:ℕ))).trans
        (pow_le_pow_left₀ (by norm_num) (le_mul_of_one_le_right (by norm_num)
          (le_max_left (1:ℝ) (n:ℝ))) _)
    by_cases h : 0 ≤ x
    · rcases step t x h hx with hx|⟨ht,n,y,hn,hnt,hy,hx⟩
      · rw [mul_comm] at hx
        exact hx.trans (mul_le_mul_of_nonneg_left (hpow t) hb)
      · have hv : max b y ≤ b*(10*max (1:ℝ) n)^300 := by
          refine max_le (le_mul_of_one_le_right hb ?_) (ih n hnt hy)
          exact (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 10)).trans (hpow n)
        calc
          _ ≤ 10^22 * (b*(10*max (1:ℝ) n)^300) :=
            hx.trans (mul_le_mul_of_nonneg_left hv (by positivity))
          _ = b * (10^22*(10*max (1:ℝ) n)^300) := mul_left_comm _ _ _
          _ ≤ _ := mul_le_mul_of_nonneg_left (contraction ht hn) hb
    · exact (le_of_not_ge h).trans (by positivity)

end R3.Count

end

/-! A finite replacement for the tail integration in the triple-star estimate
of the manuscript submitted by Ryan Alweiss, Hexagon 2612.02598v2, §2.
Each bad point is charged to one integer selected by its clipped errors. -/
noncomputable section
open scoped Classical
open Finset Filter
namespace R3
namespace Tail

private def charge (q h m : ℕ) (z : ℝ) (M : Fin q → ℝ) :=
  ((m:ℝ)/256)^h * ((z / 2^q)^h * ∏ l, M l ^ (h*(m-1)))

private theorem charge_eq (q h m : ℕ) (z : ℝ) (M : Fin q → ℝ) (he : Even h) :
    charge q h m z M =
      ((m:ℝ)/256 * (|z|/2^q * ∏ l, M l ^ (m-1)))^h := by
  unfold charge
  rw [mul_pow, mul_pow (|z| / _), div_pow, div_pow, div_pow, he.pow_abs,
    ← Finset.prod_pow]
  simp only [← pow_mul, Nat.mul_comm (m-1) h]

private theorem charge_nn (q h m : ℕ) (z : ℝ) (M : Fin q → ℝ) (he : Even h) :
    0 ≤ charge q h m z M := by
  rw [charge_eq _ _ _ _ _ he]
  exact he.pow_nonneg _

private theorem choose_scale {α b : ℝ} (hb : 0 < b) (ha : b ≤ α) :
    ∃ m : ℕ, 1 ≤ m ∧ m ≤ ⌈1/b⌉₊ ∧ 1/2 ≤ m*α ∧ ((m-1:ℕ):ℝ)*α ≤ 1/2 := by
  have hp := hb.trans_le ha
  let m := ⌈1/(2*α)⌉₊
  have hg : 1/(2*α) ≤ (m:ℝ) := Nat.le_ceil _
  have hm : 1 ≤ m := by
    have : (0:ℝ) < m := (by positivity : 0 < 1/(2*α)).trans_le hg
    exact_mod_cast this
  refine ⟨m,hm,Nat.ceil_mono (one_div_le_one_div_of_le hb (by linarith)),?_,?_⟩
  · have := (div_le_iff₀ (by positivity : 0 < 2*α)).mp hg
    linarith
  · have ht : (m:ℝ) < 1/(2*α)+1 := Nat.ceil_lt_add_one (by positivity)
    have := (lt_div_iff₀ (by positivity : 0 < 2*α)).mp (show (m:ℝ)-1 < 1/(2*α) by linarith)
    rw [Nat.cast_sub hm,Nat.cast_one]
    linarith

private theorem large_charge {q h m : ℕ} (hq : q = 2 ∨ q = 3) (hh : Even h)
    {α z : ℝ} (M : Fin q → ℝ) (hα : α ≤ 1)
    (hz : 999999*α ≤ |z|) (hm : ∀ l, 1-α ≤ M l)
    (hl : 1/2 ≤ m*α) (hu : ((m-1:ℕ):ℝ)*α ≤ 1/2) :
    1 ≤ charge q h m z M := by
  have h1 (l : Fin q) : (1:ℝ)/2 ≤ M l ^ (m-1) := by
    have ha := one_add_mul_le_pow (show -2 ≤ -α by linarith) (m-1)
    apply le_trans _ (pow_le_pow_left₀ (by linarith : 0 ≤ 1-α) (hm l) (m-1))
    rw [sub_eq_add_neg]
    linarith
  have h2 : (1:ℝ)/8 ≤ ∏ l, M l^(m-1) := by
    refine le_trans ?_ (Finset.prod_le_prod₀ (fun _ _ => by norm_num : ∀ l ∈ univ,
        (0:ℝ) ≤ 1/2) (fun l _ => h1 l))
    rw [prod_const,card_univ,Fintype.card_fin]
    rcases hq with hq|hq <;> rw [hq] <;> norm_num
  have h3 : (2:ℝ)^q ≤ 8 := by rcases hq with hq|hq <;> rw [hq] <;> norm_num
  rw [charge_eq _ _ _ _ _ hh]
  apply one_le_pow₀
  calc
    _ ≤ (m:ℝ)/256 * (|z|/8 * (1/8)) := by
      nlinarith [mul_le_mul_of_nonneg_left hz (by positivity : 0 ≤ (m:ℝ))]
    _ ≤ _ := by gcongr

variable {Ω J : Type} [Fintype Ω] [Fintype J]

private def scale (b : ℝ) (H : J → Ω → ℝ) (x : Ω) := b + ∑ j, min 1 |H j x - 1|

omit [Fintype Ω] in
private theorem point {q h : ℕ} {b : ℝ} (hq : q=2 ∨ q=3) (hev : Even h)
    (hb : 0 < b) (S Z : Ω → ℝ) (H : J → Ω → ℝ) (M : Fin q → Ω → ℝ)
    (hS : ∀ x, |S x - 1| ≤ |Z x| + ∑ j, |H j x - 1|)
    (hM : ∀ l x, 1 - (∑ j, |H j x - 1|) ≤ M l x) (x : Ω) :
    min 1 |S x - 1| ≤ 10^6 * scale b H x +
      ∑ m ∈ Icc 1 ⌈1/b⌉₊, charge q h m (Z x) (fun l => M l x) := by
  let α := scale b H x
  have hn (j : J) (_ : j ∈ univ) : (0:ℝ) ≤ min 1 |H j x-1| := by positivity
  have ha : b ≤ α := le_add_of_nonneg_right (sum_nonneg hn)
  have hp : 0 ≤ 10^6 * scale b H x := mul_nonneg (by norm_num) (hb.le.trans ha)
  have hfee (m : ℕ) (_ : m ∈ Icc 1 ⌈1/b⌉₊) :
      0 ≤ charge q h m (Z x) (fun l => M l x) := charge_nn _ _ _ _ _ hev
  by_cases hs : min 1 |S x - 1| ≤ 10^6 * α
  · exact hs.trans (le_add_of_nonneg_right (sum_nonneg hfee))
  have hα : α < 1 := by linarith [min_le_left (1:ℝ) |S x-1|, hb.trans_le ha]
  have hs' : (∑ j, |H j x - 1|) ≤ α := by
    have hm (j : J) (hj : j ∈ univ) : min 1 |H j x-1| = |H j x-1| := by
      have hl := single_le_sum hn hj
      have : min 1 |H j x-1| < 1 := by unfold α scale at hα; linarith
      exact min_eq_right (by grind)
    unfold α scale
    rw [sum_congr rfl hm]
    exact le_add_of_nonneg_left hb.le
  obtain ⟨m,h1,h2,hl,hu⟩ := choose_scale hb ha
  have hz : 999999*α ≤ |Z x| := by linarith [hS x,min_le_right (1:ℝ) |S x-1|]
  have hc := large_charge hq hev (fun l => M l x) hα.le hz
    (fun l => by linarith [hM l x]) hl hu
  exact (min_le_left _ _).trans ((hc.trans (single_le_sum hfee (mem_Icc.mpr ⟨h1,h2⟩))).trans
    (le_add_of_nonneg_left hp))

private theorem exp_budget {h m : ℕ} {b : ℝ} (hm : 1 ≤ m) (hh : 100 ≤ h)
    (hh' : Real.exp (-(h:ℝ)/100) ≤ b) :
    ((m:ℝ)/256)^h * (Real.exp (2*h)*(1/(m:ℝ))^h) ≤ b^2 := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hp : (100:ℝ) ≤ h := by exact_mod_cast hh
  have hb : Real.exp (-(h:ℝ)) ≤ b := (Real.exp_le_exp.mpr (by linarith only [hp])).trans hh'
  have h4 : Real.exp 4 ≤ 256 := by
    have h3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
    calc
      _ = Real.exp 1 ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
      _ ≤ 3^4 := pow_le_pow_left₀ (Real.exp_pos _).le h3 _
      _ ≤ _ := by norm_num
  have hx : Real.exp 2/256 ≤ Real.exp (-2) := by
    rw [Real.exp_neg, ← one_div, div_le_div_iff₀ (by norm_num) (Real.exp_pos 2),
      ← Real.exp_add]
    norm_num
    exact h4
  calc
    _ = (Real.exp 2 / 256)^h := by
      rw [mul_comm (2:ℝ), Real.exp_nat_mul, ← mul_pow, ← mul_pow]
      congr 1
      field_simp
    _ ≤ Real.exp (-2)^h := pow_le_pow_left₀ (by positivity) hx _
    _ = Real.exp (-(h:ℝ))^2 := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
    _ ≤ b^2 := pow_le_pow_left₀ (Real.exp_pos _).le hb _

private theorem total_charge {q h : ℕ} {b : ℝ} (μ : Ω → ℝ)
    (hb : 0 < b) (hb' : b ≤ 1/10^6) (hh : 100 ≤ h)
    (hh' : Real.exp (-(h:ℝ)/100) ≤ b) (Z : Ω → ℝ) (M : Fin q → Ω → ℝ)
    (hmom : ∀ m : ℕ, 1 ≤ m → m ≤ ⌈1/b⌉₊ →
      (∑ x, μ x * ((Z x / 2^q)^h * ∏ l, M l x ^ (h*(m-1)))) ≤
        Real.exp (2*h) * (1/(m:ℝ))^h) :
    (∑ x, μ x * (∑ m ∈ Icc 1 ⌈1/b⌉₊, charge q h m (Z x) (fun l => M l x))) ≤ 2*b := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ _m ∈ Icc 1 ⌈1/b⌉₊, b^2 := by
      refine Finset.sum_le_sum fun m hm => ?_
      obtain ⟨hl,hu⟩ := mem_Icc.mp hm
      have h := mul_le_mul_of_nonneg_left (hmom m hl hu)
        (show 0 ≤ ((m:ℝ)/256)^h by positivity)
      refine le_trans ?_ (h.trans (exp_budget hl hh hh'))
      rw [Finset.mul_sum]
      exact le_of_eq (sum_congr rfl fun x _ => mul_left_comm _ _ _)
    _ ≤ 2*b := by
      rw [sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
      have hc := Nat.ceil_lt_add_one (show 0 ≤ 1/b by positivity)
      refine le_trans (mul_le_mul_of_nonneg_right hc.le (sq_nonneg _)) ?_
      have hb1 : b ≤ 1 := by linarith
      field_simp
      nlinarith

private theorem total_scale (μ : Ω → ℝ) (H : J → Ω → ℝ) {b η : ℝ}
    (ht : ∑ x, μ x ≤ 2) (hj : Fintype.card J ≤ 7) (hb : 0 < b) (he : b ≤ η)
    (hH : ∀ j, (∑ x, μ x * min 1 |H j x-1|) ≤ η) :
    (∑ x, μ x * scale b H x) ≤ 9*η := by
  simp only [scale,mul_add,Finset.mul_sum,Finset.sum_add_distrib, ← Finset.sum_mul]
  rw [Finset.sum_comm]
  have h1 := Finset.sum_le_sum (s := (univ : Finset J)) (fun j _ => hH j)
  rw [sum_const, card_univ, nsmul_eq_mul] at h1
  have h2 : (Fintype.card J:ℝ) ≤ 7 := by exact_mod_cast hj
  linarith [mul_le_mul_of_nonneg_right ht hb.le, mul_le_mul_of_nonneg_right h2 (hb.le.trans he)]

end Tail
theorem scalar_tail {Ω J : Type} [Fintype Ω] [Fintype J]
    (μ : Ω → ℝ) (q h : ℕ) (b η : ℝ) (S Z : Ω → ℝ) (H : J → Ω → ℝ)
    (M : Fin q → Ω → ℝ)
    (hn : ∀ x, 0 ≤ μ x) (ht : ∑ x, μ x ≤ 2)
    (hq : q=2 ∨ q=3) (hj : Fintype.card J ≤ 7)
    (hb : 0 < b) (hb' : b ≤ 1/10^6) (he : b ≤ η)
    (hh : 100 ≤ h) (hev : Even h) (hh' : Real.exp (-(h:ℝ)/100) ≤ b)
    (hS : ∀ x, |S x - 1| ≤ |Z x| + ∑ j, |H j x - 1|)
    (hM : ∀ l x, 1 - (∑ j, |H j x - 1|) ≤ M l x)
    (hH : ∀ j, (∑ x, μ x * min 1 |H j x-1|) ≤ η)
    (hmom : ∀ m : ℕ, 1 ≤ m → m ≤ ⌈1/b⌉₊ →
      (∑ x, μ x * ((Z x / 2^q)^h * ∏ l, M l x ^ (h*(m-1)))) ≤
        Real.exp (2*h) * (1/(m:ℝ))^h) :
    (∑ x, μ x * min 1 |S x - 1|) ≤ 10^9 * η := by
  have hA := Tail.total_scale μ H ht hj hb he hH
  have hB := Tail.total_charge μ hb hb' hh hh' Z M hmom
  calc
    _ ≤ ∑ x, μ x * (10^6 * Tail.scale b H x +
        ∑ m ∈ Icc 1 ⌈1/b⌉₊, Tail.charge q h m (Z x) (fun l => M l x)) :=
      sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
        (Tail.point hq hev hb S Z H M hS hM x) (hn x)
    _ = 10^6 * (∑ x, μ x * Tail.scale b H x) +
        ∑ x, μ x * (∑ m ∈ Icc 1 ⌈1/b⌉₊, Tail.charge q h m (Z x) (fun l => M l x)) := by
      simp only [mul_add, sum_add_distrib, Finset.mul_sum, mul_left_comm (10^6:ℝ)]
    _ ≤ _ := by linarith

end R3

end

noncomputable section
open scoped Classical
open Finset Filter
namespace R3.Count

variable {I V : Type} [DecidableEq I]

def touching (i : I) (E : Finset (Finset I)) (A : Finset I) :=
  E.filter (fun e => i ∈ e ∧ e ⊆ insert i A)

def across (E : Finset (Finset I)) (A B : Finset I) :=
  E.filter (fun e => e ⊆ A ∪ B ∧ ¬ Disjoint e A ∧ ¬ Disjoint e B)

def crossing (i : I) (T : Finset (Finset I)) (A B : Finset I) :=
  T.filter (fun e => i ∈ e ∧ e ⊆ insert i (A ∪ B) ∧ ¬ Disjoint e A ∧ ¬ Disjoint e B)

def arms (K F : Fac I V) (E T : Finset (Finset I)) (i : I) (A : Finset I)
    (x : I → V) (w : V) : ℝ :=
  vw K F (touching i E A) (touching i T A) (Function.update x i w)

def bridge (F : Fac I V) (T : Finset (Finset I)) (i : I) (A B : Finset I)
    (x : I → V) (w : V) : ℝ :=
  mulF F (crossing i T A B) (Function.update x i w)

variable [Fintype I] [Fintype V]

def star (ν : I → Prob V) (K F : Fac I V) (E T : Finset (Finset I)) (i : I)
    (A : Finset I) (x : I → V) : ℝ := (ν i).avg (arms K F E T i A x)

def clipped (x : ℝ) := min 1 |x-1|

def err (ν : I → Prob V) (K F : Fac I V) (E T : Finset (Finset I)) (i : I)
    (A : Finset I) : ℝ :=
  (Prob.pi ν).avg (fun x => view K F E T A x * clipped (star ν K F E T i A x))

structure Valid (P : Budget) (ν : I → Prob V) (K F : Fac I V)
    (S : Finset I) (E T : Finset (Finset I)) : Prop extends Legal P ν K F S E T where
  pair : ∀ e ∈ E, 1-P.δ ≤ (Prob.pi ν).avg (K e)
  face : ∀ f ∈ T, 1-P.δ ≤ (Prob.pi ν).avg (fun x => kg K f x * F f x)

end R3.Count

end

/-!
Deletion of graph and triple factors. We separate errors charged to a leaf
mask from those paid at the full caps. See the manuscript submitted by
Ryan Alweiss, Hexagon 2612.02598v2, §2.
-/
noncomputable section
open scoped Classical
open Finset Filter
namespace R3
namespace Deletion
variable {I V : Type} [DecidableEq I]

/-- After freezing the complement of the scope, a normalized product of
unary masks. The cap is kept outside so its later cancellation is exact. -/
private def Unary (s : Finset I) (c : ℝ) (g : (I → V) → ℝ) : Prop :=
  ∀ y, ∃ u : I → V → ℝ, (∀ i ∈ s, Mask (u i)) ∧
    ∀ x, g (splice s x y) = c * maskOne s u x

private def Binary (s : Finset I) (c : ℝ) (g : (I → V) → ℝ) : Prop :=
  ∀ y, ∃ v : Fac I V, (∀ a ∈ pairs s, Depends a (v a) ∧ Mask (v a)) ∧
    ∀ x, g (splice s x y) = c * kg v s x

private theorem narrow {s r : Finset I} (hr : r.card = 2) (hn : ¬ r ⊆ s) :
    (s ∩ r).card ≤ 1 := by
  have hp : s ∩ r ⊂ r :=
    ⟨inter_subset_right, fun h => hn (h.trans inter_subset_left)⟩
  have := card_lt_card hp
  omega

private theorem no_pair {s r : Finset I} (h : ∀ a ∈ pairs s, ¬a ⊆ r) :
    (s ∩ r).card ≤ 1 := by
  by_contra! hn
  obtain ⟨a,ha,hc⟩ := exists_subset_card_eq (show 2 ≤ (s ∩ r).card by omega)
  exact h a (mem_powersetCard.mpr ⟨ha.trans inter_subset_left,hc⟩)
    (ha.trans inter_subset_right)

private theorem atom_of_narrow {s r : Finset I} (hs : s.Nonempty)
    (ht : (s ∩ r).card ≤ 1) :
    ∃ i ∈ s, ∀ j ∈ r, j ∈ s → j = i := by
  by_cases h : (s ∩ r).Nonempty
  · obtain ⟨i,hi⟩ := h
    exact ⟨i,(mem_inter.mp hi).1,fun j hj hjs =>
      card_le_one.mp ht j (mem_inter.mpr ⟨hjs,hj⟩) i hi⟩
  · obtain ⟨i,hi⟩ := hs
    exact ⟨i,hi,fun j hj hjs => (h ⟨j,mem_inter.mpr ⟨hjs,hj⟩⟩).elim⟩

private theorem unary_of_small {s r : Finset I} (hs : s.Nonempty)
    (ht : (s ∩ r).card ≤ 1) {c : ℝ} (hc : 0 < c)
    {g : (I → V) → ℝ} (hd : Depends r g) (hg : ∀ x, 0 ≤ g x ∧ g x ≤ c) :
    Unary s c g := by
  obtain ⟨i,hi,h⟩ := atom_of_narrow hs ht
  intro y
  let u (j : I) (v : V) := if j = i then g (splice s (fun _ => v) y)/c else 1
  refine ⟨u,?_,?_⟩
  · intro j _ v
    unfold u
    split
    · exact ⟨div_nonneg (hg _).1 hc.le, (div_le_one hc).mpr (hg _).2⟩
    · exact ⟨zero_le_one,le_rfl⟩
  intro x
  rw [maskOne, prod_eq_single_of_mem i hi]
  · simp only [u, ↓reduceIte, mul_div_cancel₀ _ hc.ne']
    apply hd
    intro j hj
    by_cases he : j ∈ s
    · simp [splice,h j hj he,hi]
    · simp [splice,he]
  · intro j _ hn
    simp [u,hn]

private theorem binary_of_proper {s r : Finset I} (hs : s.card = 3)
    (ht : ¬s ⊆ r) {c : ℝ} (hc : 0 < c)
    {g : (I → V) → ℝ} (hd : Depends r g) (hg : ∀ x, 0 ≤ g x ∧ g x ≤ c) :
    Binary s c g := by
  obtain ⟨i,hi,hnot⟩ := not_subset.mp ht
  have he : s.erase i ∈ pairs s :=
    mem_powersetCard.mpr ⟨erase_subset _ _,by rw [card_erase_of_mem hi,hs]⟩
  intro y
  let v (a : Finset I) (x : I → V) := if a = s.erase i then g (splice s x y)/c else 1
  refine ⟨v,?_,?_⟩
  · intro a _
    constructor
    · intro x z hx
      unfold v
      by_cases ha : a = s.erase i
      · subst a
        simp only [↓reduceIte]
        apply congrArg (· / c)
        apply hd
        intro j hj
        by_cases hj' : j ∈ s
        · simpa [splice,hj'] using hx j (mem_erase.mpr ⟨ne_of_mem_of_not_mem hj hnot,hj'⟩)
        · simp [splice,hj']
      · simp [ha]
    · intro x
      unfold v
      split
      · exact ⟨div_nonneg (hg _).1 hc.le, (div_le_one hc).mpr (hg _).2⟩
      · exact ⟨zero_le_one,le_rfl⟩
  intro x
  rw [kg,mulF,prod_eq_single_of_mem (s.erase i) he]
  · simp only [v, ↓reduceIte,mul_div_cancel₀ _ hc.ne']
  · intro a _ hn
    simp [v,hn]

private theorem product_mask {α : Type} {a b : α → ℝ} (ha : Mask a) (hb : Mask b) :
    Mask (fun x => a x*b x) := fun x =>
  ⟨mul_nonneg (ha x).1 (hb x).1, (mul_le_of_le_one_right (ha x).1 (hb x).2).trans (ha x).2⟩

private theorem unary_mul {s : Finset I} {c d : ℝ} {g h : (I → V) → ℝ}
    (hg : Unary s c g) (hh : Unary s d h) :
    Unary s (c*d) (fun x => g x*h x) := by
  intro y
  obtain ⟨u,hu,heu⟩ := hg y
  obtain ⟨v,hv,hev⟩ := hh y
  refine ⟨fun i a => u i a * v i a,fun i hi => product_mask (hu _ hi) (hv _ hi),?_⟩
  intro x
  simp only [heu,hev,maskOne,prod_mul_distrib]
  ring

private theorem binary_mul {s : Finset I} {c d : ℝ} {g h : (I → V) → ℝ}
    (hg : Binary s c g) (hh : Binary s d h) :
    Binary s (c*d) (fun x => g x*h x) := by
  intro y
  obtain ⟨u,hu,heu⟩ := hg y
  obtain ⟨v,hv,hev⟩ := hh y
  refine ⟨fun i a => u i a * v i a,fun i hi =>
    ⟨fun a b h => congrArg₂ (·*·) ((hu _ hi).1 _ _ h) ((hv _ hi).1 _ _ h),
      product_mask (hu _ hi).2 (hv _ hi).2⟩,?_⟩
  intro x
  simp only [heu,hev,kg,mulF,prod_mul_distrib]
  ring

private theorem unary_prod {J : Type} {s : Finset I} {c : ℝ} (A : Finset J)
    (g : J → (I → V) → ℝ) (h : ∀ j ∈ A, Unary s c (g j)) :
    Unary s (c^A.card) (fun x => ∏ j ∈ A, g j x) := by
  induction A using Finset.induction_on with
  | empty =>
    intro y
    refine ⟨fun _ _ => 1, fun _ _ _ => ⟨zero_le_one,le_rfl⟩,?_⟩
    simp [maskOne]
  | @insert j A hj ih =>
    simp only [card_insert_of_notMem hj,prod_insert hj,pow_succ']
    exact unary_mul (h _ (mem_insert_self ..)) (ih fun k hk => h k (mem_insert_of_mem hk))

private theorem binary_prod {J : Type} {s : Finset I} {c : ℝ} (A : Finset J)
    (g : J → (I → V) → ℝ) (h : ∀ j ∈ A, Binary s c (g j)) :
    Binary s (c^A.card) (fun x => ∏ j ∈ A, g j x) := by
  induction A using Finset.induction_on with
  | empty =>
    intro y
    refine ⟨fun _ _ => 1, fun _ _ =>
      ⟨fun _ _ _ => rfl, fun _ => ⟨zero_le_one,le_rfl⟩⟩,?_⟩
    simp [kg,mulF]
  | @insert j A hj ih =>
    simp only [card_insert_of_notMem hj,prod_insert hj,pow_succ']
    exact binary_mul (h _ (mem_insert_self ..)) (ih fun k hk => h k (mem_insert_of_mem hk))

private theorem unary_fac {s : Finset I} (hs : s.Nonempty) {K : Fac I V}
    {E : Finset (Finset I)} {L : ℝ} (hk : BoundedFac K E L)
    (hn : ∀ a ∈ E, (s ∩ a).card ≤ 1) :
    Unary s (Real.exp ((E.card:ℝ)*L)) (mulF K E) := by
  rw [Real.exp_nat_mul]
  exact unary_prod E K fun a ha =>
    unary_of_small hs (hn _ ha) (Real.exp_pos _) (hk a ha).1 (hk a ha).2

private theorem binary_fac {s : Finset I} (hs : s.card = 3) {K : Fac I V}
    {E : Finset (Finset I)} {L : ℝ} (hk : BoundedFac K E L)
    (hn : ∀ a ∈ E, ¬ s ⊆ a) :
    Binary s (Real.exp ((E.card:ℝ)*L)) (mulF K E) := by
  rw [Real.exp_nat_mul]
  exact binary_prod E K fun a ha =>
    binary_of_proper hs (hn _ ha) (Real.exp_pos _) (hk a ha).1 (hk a ha).2

private theorem remask {s : Finset I} (hs : s.Nonempty) {r : Finset I}
    (ht : (s ∩ r).card ≤ 1) {g : (I → V) → ℝ} (hd : Depends r g) (hg : Mask g) :
    Unary s 1 g :=
  unary_of_small hs ht zero_lt_one hd hg

private theorem narrow_rev {s r : Finset I} (hs : s.card = 2) (h : ¬s ⊆ r) :
    (s ∩ r).card ≤ 1 := by rw [inter_comm]; exact narrow hs h

variable [Fintype I] [Fintype V]

private theorem avg_slice (ν : I → Prob V) (s : Finset I) (g : (I → V) → ℝ) :
    (Prob.pi ν).avg g =
      (Prob.pi ν).avg (fun y => (Prob.pi ν).avg (fun x => g (splice s x y))) :=
  (Prob.avg_pi_splice ν s g).symm.trans
    ((Prob.pi ν).avg_comm (Prob.pi ν) (fun x y => g (splice s x y)))

private theorem mean_unary (ν : I → Prob V) (s : Finset I) (u : I → V → ℝ) :
    (Prob.pi ν).avg (maskOne s u) = ∏ i ∈ s, (ν i).avg (u i) :=
  Prob.avg_pi_prod ν s u

private theorem drop_edge (ν : I → Prob V) {K : Fac I V} {s : Finset I}
    {lam H c : ℝ} (hku : KU ν K s lam H) (hK : Depends s (K s))
    (hc : 0 ≤ c) {g : (I → V) → ℝ} (hg : Unary s c g) :
    (Prob.pi ν).avg (fun x => K s x * g x) ≤
      lam * (Prob.pi ν).avg g + c * Real.exp (-H) := by
  let P := Prob.pi ν
  rw [avg_slice ν s (fun x => K s x * g x), avg_slice ν s g,
      ← Prob.avg_const_mul, ← P.avg_const (c * Real.exp (-H)), ← Prob.avg_add]
  apply P.avg_mono
  intro y
  obtain ⟨u,hu,he⟩ := hg y
  have hk (x : I → V) : K s (splice s x y) = K s x :=
    hK _ _ (by intro i hi; simp [splice,hi])
  simp only [he,hk]
  calc
    _ = c * P.avg (fun x => K s x * maskOne s u x) := by
      rw [← P.avg_const_mul]
      simp only [P, mul_left_comm c]
    _ ≤ c * (lam * (∏ i ∈ s, (ν i).avg (u i)) + Real.exp (-H)) :=
      mul_le_mul_of_nonneg_left (hku u hu) hc
    _ = _ := by
      rw [Prob.avg_const_mul, mean_unary]
      ring

private theorem drop_triple (ν : I → Prob V) {K F : Fac I V} {s : Finset I}
    {lam B H c d : ℝ} (hfu : FU ν K F s lam B H)
    (hK : ∀ a ∈ pairs s, Depends a (K a)) (hF : Depends s (F s))
    (hc : 0 ≤ c) (hd : 0 ≤ d) {g h : (I → V) → ℝ} (hg : Unary s c g) (hh : Binary s d h) :
    (Prob.pi ν).avg (fun x => kg K s x * F s x * g x * h x) ≤
      lam * (Prob.pi ν).avg (fun x => kg K s x * g x * h x) +
        d * Real.exp (-B) * (Prob.pi ν).avg g + c*d * Real.exp (-H) := by
  let P := Prob.pi ν
  rw [avg_slice ν s (fun x => kg K s x * F s x * g x * h x),
    avg_slice ν s (fun x => kg K s x * g x * h x), avg_slice ν s g,
    ← Prob.avg_const_mul, ← Prob.avg_const_mul, ← P.avg_const (c*d * Real.exp (-H)),
    ← Prob.avg_add, ← Prob.avg_add]
  apply P.avg_mono
  intro y
  obtain ⟨u,hu,heu⟩ := hg y
  obtain ⟨v,hv,hev⟩ := hh y
  have hk (x : I → V) : kg K s (splice s x y) = kg K s x := by
    refine prod_congr rfl fun a ha => hK a ha _ _ ?_
    intro i hi
    have his := (mem_powersetCard.mp ha).1 hi
    simp [splice,his]
  have hf (x : I → V) : F s (splice s x y) = F s x :=
    hF _ _ (by intro i hi; simp [splice,hi])
  simp only [heu,hev,hk,hf]
  have e1 : P.avg (fun x => kg K s x * F s x * (c * maskOne s u x) * (d * kg v s x)) =
      c*d * P.avg (fun x => kg K s x * F s x * maskOne s u x * kg v s x) := by
    rw [← P.avg_const_mul]
    exact congrArg P.avg (funext fun x => by ring)
  have e2 : P.avg (fun x => kg K s x * (c * maskOne s u x) * (d * kg v s x)) =
      c*d * P.avg (fun x => kg K s x * maskOne s u x * kg v s x) := by
    rw [← P.avg_const_mul]
    exact congrArg P.avg (funext fun x => by ring)
  rw [e1,e2,Prob.avg_const_mul,mean_unary]
  exact (mul_le_mul_of_nonneg_left (hfu u v hu hv) (mul_nonneg hc hd)).trans_eq (by ring)

/-- Repeat any sequence of single-scope estimates, charging the worst
additive error at each step. The retained scopes need not satisfy a test. -/
private theorem cascade {α : Type} [DecidableEq α] {A A₀ : Finset α}
    (hsub : A₀ ⊆ A) (g : Finset α → ℝ) {lam c : ℝ} (hl : 1 ≤ lam) (hc : 0 ≤ c)
    (step : ∀ B, A₀ ⊆ B → B ⊆ A → ∀ a ∈ B \ A₀, g B ≤ lam * g (B.erase a) + c) :
    g A ≤ lam^(A \ A₀).card * (g A₀ + ((A \ A₀).card:ℝ)*c) := by
  suffices h : ∀ B, A₀ ⊆ B → B ⊆ A →
      g B ≤ lam^(B \ A₀).card * (g A₀ + ((B \ A₀).card:ℝ)*c) from
    h A hsub (Subset.refl A)
  intro B
  refine Finset.strongInductionOn B ?_
  · intro B ih hlo hhi
    by_cases he : B ⊆ A₀
    · rw [he.antisymm hlo]
      simp
    obtain ⟨a,ha,ha₀⟩ := not_subset.mp he
    have hm : a ∈ B \ A₀ := mem_sdiff.mpr ⟨ha,ha₀⟩
    have heq : B.erase a \ A₀ = (B \ A₀).erase a := by
      ext b
      simp only [Finset.mem_sdiff,mem_erase,and_assoc]
    have hcard : (B \ A₀).card = (B.erase a \ A₀).card+1 := by
      rw [heq,card_erase_of_mem hm]
      have := card_pos.mpr (show (B \ A₀).Nonempty from ⟨a,hm⟩)
      omega
    have hnext : A₀ ⊆ B.erase a := fun b hb =>
      mem_erase.mpr ⟨ne_of_mem_of_not_mem hb ha₀,hlo hb⟩
    have hi := ih (B.erase a) (erase_ssubset ha) hnext ((erase_subset _ _).trans hhi)
    apply (step B hlo hhi a hm).trans
    rw [hcard,pow_succ',Nat.cast_add,Nat.cast_one]
    have hl' := zero_le_one.trans hl
    have hm' : 1 ≤ lam * lam^(B.erase a \ A₀).card :=
      one_le_mul_of_one_le_of_one_le hl (one_le_pow₀ hl)
    have hw := mul_le_mul_of_nonneg_right hm' hc
    rw [one_mul] at hw
    exact (add_le_add (mul_le_mul_of_nonneg_left hi hl') hw).trans_eq (by ring)

omit [DecidableEq I] [Fintype I] [Fintype V] in
private theorem partial_fac {K : Fac I V} {E A : Finset (Finset I)} {L : ℝ}
    (hk : BoundedFac K E L) (ha : A ⊆ E) : BoundedFac K A L :=
  fun e he => hk e (ha he)

private theorem graph_scaled (ν : I → Prob V) (K : Fac I V)
    (E E₀ : Finset (Finset I)) (lam L H : ℝ) (g : (I → V) → ℝ) (c : ℝ)
    (hsub : E₀ ⊆ E) (hc : ∀ e ∈ E, e.card = 2) (hK : BoundedFac K E L)
    (hl : 1 ≤ lam) (hL : 0 ≤ L)
    (hku : ∀ e ∈ E \ E₀, KU ν K e lam H) (hc' : 0 ≤ c)
    (hg : ∀ e ∈ E \ E₀, Unary e c g) :
    (Prob.pi ν).avg (fun x => mulF K E x * g x) ≤
      lam^(E \ E₀).card * ((Prob.pi ν).avg (fun x => mulF K E₀ x * g x) +
        ((E \ E₀).card : ℝ) * (c * Real.exp ((E.card:ℝ)*L-H))) := by
  let G (B : Finset (Finset I)) := (Prob.pi ν).avg (fun x => mulF K B x * g x)
  apply cascade hsub G hl (by positivity)
  intro B _ hb a ha
  obtain ⟨haB,ha₀⟩ := mem_sdiff.mp ha
  have haE := hb haB
  have ha' : a ∈ E \ E₀ := mem_sdiff.mpr ⟨haE,ha₀⟩
  have hsize := hc a haE
  have hsub' : B.erase a ⊆ E := (erase_subset _ _).trans hb
  have hv : Unary a (Real.exp (((B.erase a).card:ℝ)*L)) (mulF K (B.erase a)) := by
    refine unary_fac (card_pos.mp (by omega)) (partial_fac hK hsub') ?_
    intro b h
    have he := hc _ (hsub' h)
    exact narrow he (fun hba => (mem_erase.mp h).1
      (eq_of_subset_of_card_le hba (by omega)))
  have hstep := drop_edge ν (hku a ha') (hK _ haE).1
    (mul_nonneg (Real.exp_pos _).le hc') (unary_mul hv (hg a ha'))
  have id (x : I → V) : mulF K B x * g x = K a x * (mulF K (B.erase a) x * g x) := by
    rw [mulF, ← prod_erase_mul _ _ haB,mulF]
    ring
  unfold G
  simp_rw [id]
  apply hstep.trans
  apply add_le_add_right
  rw [mul_right_comm, ← Real.exp_add, ← sub_eq_add_neg, mul_comm _ c]
  apply mul_le_mul_of_nonneg_left _ hc'
  apply Real.exp_le_exp.mpr
  have hs' := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card hsub')) hL
  linarith

private theorem graph_masks (ν : I → Prob V) (K : Fac I V) (E E₀ : Finset (Finset I))
    (lam L H : ℝ) {J : Type} [Fintype J] (S : J → Finset I) (w : J → (I → V) → ℝ)
    (hsub : E₀ ⊆ E) (hc : ∀ e ∈ E, e.card = 2) (hK : BoundedFac K E L)
    (hl : 1 ≤ lam) (hL : 0 ≤ L)
    (hku : ∀ e ∈ E \ E₀, KU ν K e lam H)
    (hw : ∀ j, Depends (S j) (w j) ∧ Mask (w j))
    (hs : ∀ j, ∀ e ∈ E \ E₀, ¬e ⊆ S j) :
    (Prob.pi ν).avg (fun x => mulF K E x * ∏ j, w j x) ≤
      lam^(E \ E₀).card * ((Prob.pi ν).avg (fun x => mulF K E₀ x * ∏ j, w j x) +
        ((E \ E₀).card : ℝ) * Real.exp ((E.card:ℝ)*L-H)) := by
  have hg (a : Finset I) (ha : a ∈ E \ E₀) : Unary a 1 (fun x => ∏ j, w j x) := by
    have he := hc _ (mem_sdiff.mp ha).1
    have hne : a.Nonempty := card_pos.mp (by omega)
    simpa only [one_pow] using unary_prod (c := 1) univ w (fun j _ =>
      remask hne (narrow_rev he (hs j a ha)) (hw j).1 (hw j).2)
  simpa only [one_mul] using graph_scaled ν K E E₀ lam L H _ 1
    hsub hc hK hl hL hku zero_le_one hg

/-- Pure-graph charge in a middle error, preserving the distinguished mask. -/
private theorem graph_charge (ν : I → Prob V) (K : Fac I V) {E A : Finset (Finset I)}
    (hsub : A ⊆ E) {lam L H : ℝ} (hc : ∀ e ∈ E, e.card = 2) (hK : BoundedFac K E L)
    (hl : 1 ≤ lam) (hL : 0 ≤ L) (hku : ∀ e ∈ E, KU ν K e lam H)
    {R : Finset I} {M : (I → V) → ℝ} (hRM : Depends R M) (hM : Mask M)
    (hR : ∀ e ∈ E, ¬ e ⊆ R) :
    (Prob.pi ν).avg (fun x => mulF K A x * M x) ≤
      lam^E.card * ((Prob.pi ν).avg M + (E.card:ℝ)*Real.exp ((E.card:ℝ)*L-H)) := by
  have hu (a : Finset I) (ha : a ∈ A \ ∅) : Unary a 1 M := by
    have he := hsub (mem_sdiff.mp ha).1
    exact remask (card_pos.mp (by rw [hc _ he]; decide))
      (narrow_rev (hc _ he) (hR _ he)) hRM hM
  have hh := graph_scaled ν K A ∅ lam L H M 1 (empty_subset _) (fun a ha => hc _ (hsub ha))
    (partial_fac hK hsub) hl hL (fun a ha => hku _ (hsub (mem_sdiff.mp ha).1)) zero_le_one hu
  have h0 (x : I → V) : mulF K ∅ x = 1 := by simp [mulF]
  simp only [sdiff_empty,h0,one_mul] at hh
  have hp : 0 ≤ lam := by linarith
  have hmass := (Prob.pi ν).avg_nonneg (f := M) (fun x => (hM x).1)
  have hs := card_le_card hsub
  apply hh.trans
  gcongr

private def mass (ν : I → Prob V) (K F : Fac I V) (E T : Finset (Finset I))
    (M N : (I → V) → ℝ) : ℝ :=
  (Prob.pi ν).avg fun x => mulF K E x * mulF F T x * M x * N x

private def fee (lam L D B H a : ℝ) (e t : ℕ) : ℝ :=
  Real.exp ((t:ℝ)*D-B) * (lam^e * (a+(e:ℝ)*Real.exp ((e:ℝ)*L-H))) +
    Real.exp ((t:ℝ)*D+(e:ℝ)*L-H)

private theorem fee_nonneg {lam L D B H a : ℝ} {e t : ℕ} (hl : 1 ≤ lam) (ha : 0 ≤ a) :
    0 ≤ fee lam L D B H a e t := by
  have hp : 0 ≤ lam := by linarith
  unfold fee
  positivity

private theorem fee_bound {lam L D B H a x : ℝ} {e t e' t' : ℕ}
    (hL : 0 ≤ L) (hD : 0 ≤ D) (he : e' ≤ e) (ht : t' ≤ t)
    (hx : 0 ≤ x) (h : x ≤ lam^e * (a+(e:ℝ)*Real.exp ((e:ℝ)*L-H))) :
    Real.exp ((t':ℝ)*D) * Real.exp (-B) * x +
      Real.exp ((e':ℝ)*L) * Real.exp ((t':ℝ)*D) * Real.exp (-H) ≤
        fee lam L D B H a e t := by
  have hdl := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr he) hL
  have hdd := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ht) hD
  unfold fee
  rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  exact add_le_add (mul_le_mul (Real.exp_le_exp.mpr (by linarith)) h hx (Real.exp_pos _).le)
    (Real.exp_le_exp.mpr (by linarith))

private theorem delete_triples (ν : I → Prob V) (K F : Fac I V) (E T T₀ : Finset (Finset I))
    (lam L D B H : ℝ) (R U : Finset I) (M N : (I → V) → ℝ)
    (ht : T₀ ⊆ T) (hs : SimpleScopes E T)
    (hK : BoundedFac K E L) (hF : BoundedFac F T D)
    (hl : 1 ≤ lam) (hL : 0 ≤ L) (hD : 0 ≤ D)
    (hku : ∀ e ∈ E, KU ν K e lam H) (hfu : ∀ f ∈ T \ T₀, FU ν K F f lam B H)
    (hRM : Depends R M) (hM : Mask M) (hUN : Depends U N) (hN : Mask N)
    (hR : ∀ e ∈ E, ¬e ⊆ R) (hUT : ∀ f ∈ T \ T₀, ¬f ⊆ U) :
    mass ν K F E T M N ≤ lam^(T \ T₀).card *
      (mass ν K F E T₀ M N + ((T \ T₀).card:ℝ) *
        fee lam L D B H ((Prob.pi ν).avg M) E.card T.card) := by
  have hn := (Prob.pi ν).avg_nonneg (f := M) fun x => (hM x).1
  apply cascade ht (fun A => mass ν K F E A M N) hl (fee_nonneg hl hn)
  intro A _ ha f hfa
  have hf := (mem_sdiff.mp hfa).1
  have hfT := ha hf
  have hfd : f ∈ T \ T₀ := mem_sdiff.mpr ⟨hfT,(mem_sdiff.mp hfa).2⟩
  obtain ⟨hf3,hhost⟩ := hs.2 _ hfT
  have hp : f.Nonempty := card_pos.mp (by omega)
  let E' := E \ pairs f
  let A' := A.erase f
  have he' : E' ⊆ E := sdiff_subset
  have ha' : A' ⊆ T := (erase_subset _ _).trans ha
  have hE' : Unary f (Real.exp ((E'.card:ℝ)*L)) (mulF K E') := by
    apply unary_fac hp (partial_fac hK he')
    intro e he
    have hn2 := hs.1 e (he' he)
    exact narrow hn2 (fun hsub => (mem_sdiff.mp he).2 (mem_powersetCard.mpr ⟨hsub,hn2⟩))
  have hA' : Binary f (Real.exp ((A'.card:ℝ)*D)) (mulF F A') := by
    apply binary_fac hf3 (partial_fac hF ha')
    intro a haa hsub
    have ha3 := (hs.2 _ (ha' haa)).1
    exact (mem_erase.mp haa).1 (eq_of_subset_of_card_le hsub (by omega)).symm
  have hu := remask hp (no_pair (fun e he => hR _ (hhost he))) hRM hM
  have hv := binary_of_proper hf3 (hUT _ hfd) zero_lt_one hUN hN
  have hg := unary_mul hE' hu
  have hh := binary_mul hA' hv
  rw [mul_one] at hg hh
  have hd := drop_triple ν (hfu _ hfd) (fun a hx => (hK a (hhost hx)).1) (hF _ hfT).1
    (Real.exp_pos _).le (Real.exp_pos _).le hg hh
  have h1 (x : I → V) : mulF K E' x * kg K f x = mulF K E x := prod_sdiff hhost
  have h2 (x : I → V) : mulF F A' x * F f x = mulF F A x := prod_erase_mul _ _ hf
  have hmain (x : I → V) : kg K f x * (mulF K E' x * M x) * (mulF F A' x * N x) =
      mulF K E x * mulF F A' x * M x * N x := by
    rw [← h1 x]
    ring
  have hfull (x : I → V) : kg K f x * F f x * (mulF K E' x * M x) * (mulF F A' x * N x) =
      mulF K E x * mulF F A x * M x * N x := by
    rw [← h1 x,← h2 x]
    ring
  simp_rw [hfull,hmain] at hd
  refine hd.trans ?_
  rw [add_assoc]
  apply add_le_add_right
  have hp₀ : 0 ≤ (Prob.pi ν).avg (fun x => mulF K E' x * M x) :=
    (Prob.pi ν).avg_nonneg fun x => mul_nonneg
      (prod_nonneg fun e he => ((hK _ (he' he)).2 x).1) (hM x).1
  exact fee_bound hL hD (card_le_card he') (card_le_card ha') hp₀
    (graph_charge ν K he' hs.1 hK hl hL hku hRM hM hR)

/-- Delete the remaining pairs only once their retained triples have lost
no host. Every retained triple is unary after this freezing. -/
private theorem delete_pairs (ν : I → Prob V) (K F : Fac I V)
    (E T E₀ T₀ : Finset (Finset I)) (lam L D B H : ℝ)
    (R U : Finset I) (M N : (I → V) → ℝ)
    (he : E₀ ⊆ E) (ht : T₀ ⊆ T)
    (hs : SimpleScopes E T) (hs₀ : SimpleScopes E₀ T₀)
    (hK : BoundedFac K E L) (hF : BoundedFac F T D)
    (hl : 1 ≤ lam) (hL : 0 ≤ L) (hD : 0 ≤ D)
    (hku : ∀ e ∈ E, KU ν K e lam H)
    (hRM : Depends R M) (hM : Mask M) (hUN : Depends U N) (hN : Mask N)
    (hR : ∀ e ∈ E, ¬e ⊆ R) (hUE : ∀ e ∈ E \ E₀, ¬e ⊆ U) :
    mass ν K F E T₀ M N ≤ lam^(E \ E₀).card *
      (mass ν K F E₀ T₀ M N + ((E \ E₀).card:ℝ) *
        fee lam L D B H ((Prob.pi ν).avg M) E.card T.card) := by
  let c := Real.exp ((T₀.card:ℝ)*D)
  let g (x : I → V) := mulF F T₀ x * M x * N x
  have hg (e : Finset I) (ha : e ∈ E \ E₀) : Unary e c g := by
    have heE := (mem_sdiff.mp ha).1
    have he2 := hs.1 e heE
    have heN : e.Nonempty := card_pos.mp (by omega)
    have hu : Unary e c (mulF F T₀) := by
      apply unary_fac heN (partial_fac hF ht)
      intro f hft
      apply narrow_rev he2
      intro hsub
      exact (mem_sdiff.mp ha).2 ((hs₀.2 _ hft).2 (mem_powersetCard.mpr ⟨hsub,he2⟩))
    have hve := remask heN (narrow_rev he2 (hR _ heE)) hRM hM
    have hwe := remask heN (narrow_rev he2 (hUE _ ha)) hUN hN
    simpa only [mul_one] using unary_mul (unary_mul hu hve) hwe
  have hstep := graph_scaled ν K E E₀ lam L H g c he hs.1 hK hl hL
    (fun e he => hku e (mem_sdiff.mp he).1) (Real.exp_pos _).le hg
  have hm := (Prob.pi ν).avg_nonneg (f := M) fun x => (hM x).1
  have hp : 0 ≤ lam := by linarith
  have hc : c * Real.exp ((E.card:ℝ)*L-H) ≤
      fee lam L D B H ((Prob.pi ν).avg M) E.card T.card := by
    unfold c fee
    refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
    rw [← Real.exp_add,Real.exp_le_exp]
    have := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card ht)) hD
    linarith
  simp only [mass,mul_assoc,g] at hstep ⊢
  exact hstep.trans (mul_le_mul_of_nonneg_left
    (add_le_add_right (mul_le_mul_of_nonneg_left hc (by positivity)) _) (by positivity))

private theorem combine_bounds {a z y lam c : ℝ} {d t : ℕ}
    (hl : 1 ≤ lam) (hc : 0 ≤ c)
    (hy : a ≤ lam^t * (y + (t:ℝ)*c)) (hz : y ≤ lam^d * (z + (d:ℝ)*c)) :
    a ≤ lam^(d+t) * (z + ((d+t:ℕ):ℝ)*c) := by
  have hp : 0 ≤ lam := by linarith
  have ht : (t:ℝ)*c ≤ lam^d * ((t:ℝ)*c) :=
    le_mul_of_one_le_left (by positivity) (one_le_pow₀ hl)
  apply hy.trans
  rw [pow_add, Nat.cast_add]
  exact (mul_le_mul_of_nonneg_left (add_le_add hz ht) (by positivity : 0 ≤ lam^t)).trans_eq
    (by ring)

private theorem log_upper (x : ℝ) : x ≤ Real.exp x :=
  le_trans (by linarith : x ≤ x+1) (Real.add_one_le_exp _)

private theorem pow_upper {lam : ℝ} (hl : 1 ≤ lam) (h10 : lam ≤ 10) (d : ℕ) :
    lam^d ≤ Real.exp ((d:ℝ)*10) := by
  rw [Real.exp_nat_mul]
  exact pow_le_pow_left₀ (by linarith) (h10.trans (log_upper _)) _

private theorem fold_cost {lam L D B H b h a z : ℝ} {e t d : ℕ}
    (hl : 1 ≤ lam) (h10 : lam ≤ 10) (hD : 0 ≤ D) (ha : 0 ≤ a)
    (hd : d ≤ e+t) (hb : 0 ≤ b) (hB : b+(t:ℝ)*D+100*((e:ℝ)+t+1) ≤ B)
    (hH : h+(t:ℝ)*D+(e:ℝ)*L+100*((e:ℝ)+t+1) ≤ H) :
    lam^d * (z + (d:ℝ)*fee lam L D B H a e t) ≤
      lam^d*z + Real.exp (-b)*a + Real.exp (-h) := by
  have hdd : (d:ℝ) ≤ (e:ℝ)+t := by exact_mod_cast hd
  have h₀ : 0 ≤ lam := by linarith
  have he : (0:ℝ) ≤ e := by positivity
  have ht : (0:ℝ) ≤ t := by positivity
  have hmul : lam^d * (d:ℝ) ≤ Real.exp ((d:ℝ)*10+d) := by
    rw [Real.exp_add]
    exact mul_le_mul (pow_upper hl h10 _) (log_upper _) (by positivity) (Real.exp_pos _).le
  let m := lam^d * (d:ℝ) * Real.exp ((t:ℝ)*D-B) * lam^e
  have hm : m ≤ Real.exp (-b) := by
    calc
      _ ≤ Real.exp ((d:ℝ)*10+d) * Real.exp ((t:ℝ)*D-B) * Real.exp ((e:ℝ)*10) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hmul (Real.exp_pos _).le)
          (pow_upper hl h10 _) (by positivity) (by positivity)
      _ ≤ _ := by
        rw [← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
        linarith
  have h1 : m * (e:ℝ) * Real.exp ((e:ℝ)*L-H) ≤ Real.exp (-h-1) := by
    calc
      _ ≤ Real.exp (-b) * Real.exp e * Real.exp ((e:ℝ)*L-H) :=
        mul_le_mul_of_nonneg_right (mul_le_mul hm (log_upper _) he (Real.exp_pos _).le)
          (Real.exp_pos _).le
      _ ≤ _ := by
        rw [← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
        linarith [mul_nonneg ht hD]
  have h2 : lam^d * (d:ℝ) * Real.exp ((t:ℝ)*D+(e:ℝ)*L-H) ≤ Real.exp (-h-1) := by
    apply (mul_le_mul_of_nonneg_right hmul (Real.exp_pos _).le).trans
    rw [← Real.exp_add,Real.exp_le_exp]
    linarith
  have hsum : Real.exp (-h-1)+Real.exp (-h-1) ≤ Real.exp (-h) := by
    have h2' : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
    rw [← two_mul]
    apply (mul_le_mul_of_nonneg_right h2' (Real.exp_pos _).le).trans
    rw [← Real.exp_add, show 1+(-h-1) = -h by ring]
  calc
    _ = lam^d*z + m*a + (m * (e:ℝ) * Real.exp ((e:ℝ)*L-H) +
      lam^d * (d:ℝ) * Real.exp ((t:ℝ)*D+(e:ℝ)*L-H)) := by
        unfold m fee
        ring
    _ ≤ _ := add_le_add (add_le_add_right (mul_le_mul_of_nonneg_right hm ha) _)
      ((add_le_add h1 h2).trans hsum)

end Deletion

section
variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V]

theorem graph_delete [Nonempty V] (ν : I → Prob V) (K : Fac I V) (E E₀ : Finset (Finset I))
    (lam L H : ℝ) {J : Type} [Fintype J] (S : J → Finset I) (w : J → (I → V) → ℝ)
    (hsub : E₀ ⊆ E) (hc : ∀ e ∈ E, e.card = 2) (hK : BoundedFac K E L)
    (hl : 1 ≤ lam) (hL : 0 ≤ L)
    (hku : ∀ e ∈ E \ E₀, KU ν K e lam H)
    (hw : ∀ j, Depends (S j) (w j) ∧ Mask (w j))
    (hs : ∀ j, ∀ e ∈ E \ E₀, ¬e ⊆ S j) :
    (Prob.pi ν).avg (fun x => mulF K E x * ∏ j, w j x) ≤
      lam^(E \ E₀).card * ((Prob.pi ν).avg (fun x => mulF K E₀ x * ∏ j, w j x) +
        ((E \ E₀).card : ℝ) * Real.exp ((E.card:ℝ)*L-H)) := by
  exact Deletion.graph_masks ν K E E₀ lam L H S w hsub hc hK hl hL hku hw hs

theorem product_delete_exp [Nonempty V] (ν : I → Prob V) (K F : Fac I V)
    (E T E₀ T₀ : Finset (Finset I)) (lam L D B H b h : ℝ)
    (R U : Finset I) (M N : (I → V) → ℝ)
    (he : E₀ ⊆ E) (ht : T₀ ⊆ T)
    (hs : SimpleScopes E T) (hs₀ : SimpleScopes E₀ T₀)
    (hK : BoundedFac K E L) (hF : BoundedFac F T D)
    (hl : 1 ≤ lam) (hl' : lam ≤ 10) (hL : 0 ≤ L) (hD : 0 ≤ D)
    (hku : ∀ e ∈ E, KU ν K e lam H)
    (hfu : ∀ f ∈ T \ T₀, FU ν K F f lam B H)
    (hRM : Depends R M) (hM : Mask M) (hUN : Depends U N) (hN : Mask N)
    (hR : ∀ e ∈ E, ¬e ⊆ R) (hUE : ∀ e ∈ E \ E₀, ¬e ⊆ U)
    (hUT : ∀ f ∈ T \ T₀, ¬f ⊆ U)
    (hb : 0 ≤ b) (hB : b+(T.card:ℝ)*D+100*((E.card:ℝ)+T.card+1) ≤ B)
    (hH : h+(T.card:ℝ)*D+(E.card:ℝ)*L+100*((E.card:ℝ)+T.card+1) ≤ H) :
    (Prob.pi ν).avg (fun x => mulF K E x * mulF F T x * M x * N x) ≤
      lam^((E \ E₀).card+(T \ T₀).card) *
        (Prob.pi ν).avg (fun x => mulF K E₀ x * mulF F T₀ x * M x * N x) +
        Real.exp (-b) * (Prob.pi ν).avg M + Real.exp (-h) := by
  have hmass := (Prob.pi ν).avg_nonneg (f := M) fun x => (hM x).1
  have htstep := Deletion.delete_triples ν K F E T T₀ lam L D B H R U M N
    ht hs hK hF hl hL hD hku hfu hRM hM hUN hN hR hUT
  have hestep := Deletion.delete_pairs ν K F E T E₀ T₀ lam L D B H R U M N
    he ht hs hs₀ hK hF hl hL hD hku hRM hM hUN hN hR hUE
  have hc := Nat.add_le_add (card_le_card (sdiff_subset (s := E) (t := E₀)))
    (card_le_card (sdiff_subset (s := T) (t := T₀)))
  exact (Deletion.combine_bounds hl (Deletion.fee_nonneg hl hmass) htstep hestep).trans
    (Deletion.fold_cost hl hl' hD hmass hc hb hB hH)

end

end R3

end

/- Selection of one slot in each row of a rectangle of independent signs.
The resulting orthogonal coefficients yield the triangle bounds used for
stars of triples, cf. Hexagon 2612.02598v2, Section 2.3. -/
noncomputable section
open scoped Classical
open Finset Filter
namespace R3

theorem Prob.avg_pi_perm {J V : Type} [Fintype J] [DecidableEq J] [Fintype V]
    (P : Prob V) (W : (J → V) → ℝ) (σ : Equiv.Perm J) :
    (Prob.pi (fun _ : J => P)).avg (fun x => W (x ∘ σ)) =
      (Prob.pi (fun _ : J => P)).avg W := by
  let e : Equiv.Perm (J → V) :=
    ⟨fun x => x ∘ σ, fun y => y ∘ σ.symm,
      fun x => funext fun i => by simp, fun y => funext fun i => by simp⟩
  unfold Prob.avg
  refine Fintype.sum_equiv e _ _ fun x => ?_
  have h : (∏ i, P.w (x (σ i))) = ∏ i, P.w (x i) :=
    Fintype.prod_equiv σ _ _ fun _ => rfl
  change (∏ i, P.w (x i)) * W (x ∘ σ) = (∏ i, P.w (x (σ i))) * W (x ∘ σ)
  rw [h]

namespace Count
variable {Z X Y W I Ω J : Type} [Fintype Z] [Fintype X] [Fintype Y]
    [Fintype W] [Fintype I] [DecidableEq I] [Fintype Ω] [Fintype J]

def size3 (u : Z→ℝ) (a : Z→X→ℝ) (b : Z→Y→ℝ) (A : Z→X→Y→ℝ) : ℝ :=
  ∑ z, u z * Sch (a z) (b z) (A z)
def coef3 (P : Prob Ω) (χ : J→Ω→ℝ) (A : Ω→Z→X→Y→ℝ) (j : J) (z : Z) (x : X) (y : Y) :=
  P.avg (fun i => χ j i * A i z x y)
def tri3 (u : Z→ℝ) (a : Z→X→ℝ) (b : Z→Y→ℝ) (c : Z→W→ℝ)
    (A : Z→X→Y→ℝ) (B : Z→Y→W→ℝ) (C : Z→X→W→ℝ) :=
  ∑ z, u z * ∑ x, a z x * ∑ y, b z y * ∑ w, c z w * (A z x y * B z y w * C z x w)

theorem sign_gain [DecidableEq J] (u : Z→ℝ) (a : Z→X→ℝ) (b : Z→Y→ℝ)
    (hu : ∀ z, 0 ≤ u z) (P : Prob Ω) (χ : J→Ω→ℝ)
    (ho : ∀ i j, P.avg (fun o => χ i o * χ j o) = if i=j then 1 else 0)
    (A : Ω→Z→X→Y→ℝ) (A₀ : Z→X→Y→ℝ)
    (he : ∀ j, size3 u a b (coef3 P χ A j) = size3 u a b A₀)
    {K : ℝ} (h : ∀ o, size3 u a b (A o) ≤ K) :
    (Fintype.card J : ℝ) * size3 u a b A₀ ≤ K := by
  calc
    _ = ∑ j, size3 u a b (coef3 P χ A j) := by simp only [he, sum_const, card_univ, nsmul_eq_mul]
    _ = ∑ z, u z * ∑ j, Sch (a z) (b z) (coef3 P χ A j z) := by
      simp only [size3,mul_sum]
      exact sum_comm
    _ ≤ ∑ z, u z * P.avg (fun o => Sch (a z) (b z) (A o z)) := by
      refine sum_le_sum fun z _ => mul_le_mul_of_nonneg_left ?_ (hu z)
      exact sch_coeff (a z) (b z) P χ (fun o => A o z) ho
    _ = P.avg (fun o => size3 u a b (A o)) := by
      unfold size3
      rw [Prob.avg_sum _ _ (fun z o => u z * Sch (a z) (b z) (A o z))]
      simp only [Prob.avg_const_mul]
    _ ≤ K := P.avg_le h

theorem sign_gain_same [DecidableEq J] (u : Z→ℝ) (a : Z→X→ℝ) (b : Z→Y→ℝ)
    (hu : ∀ z, 0 ≤ u z) (ha : ∀ z x, 0 ≤ a z x)
    (P : Prob Ω) (χ : J→Ω→ℝ)
    (ho : ∀ i j, P.avg (fun o => χ i o * χ j o) = if i=j then 1 else 0)
    (A : Ω→Z→X→Y→ℝ) (A₀ : Z→X→Y→ℝ)
    (he : ∀ j z y y', (∑ x, a z x * coef3 P χ A j z x y * coef3 P χ A j z x y') =
            ∑ x, a z x * A₀ z x y * A₀ z x y')
    {K : ℝ} (h : ∀ o, size3 u a b (A o) ≤ K) :
    (Fintype.card J : ℝ) * Real.sqrt (Fintype.card J) * size3 u a b A₀ ≤ K := by
  calc
    _ = ∑ z, u z * ((Fintype.card J:ℝ) * Real.sqrt (Fintype.card J) * Sch (a z) (b z) (A₀ z)) := by
      unfold size3
      rw [mul_sum]
      exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
    _ ≤ ∑ z, u z * P.avg (fun o => Sch (a z) (b z) (A o z)) := by
      refine sum_le_sum fun z _ => mul_le_mul_of_nonneg_left ?_ (hu z)
      exact sch_coeff_same (a z) (b z) (ha z) P χ (fun o => A o z) ho (A₀ z) (fun j => he j z)
    _ = P.avg (fun o => size3 u a b (A o)) := by
      unfold size3
      rw [Prob.avg_sum _ _ (fun z o => u z * Sch (a z) (b z) (A o z))]
      simp only [Prob.avg_const_mul]
    _ ≤ K := P.avg_le h

private theorem three_fold_budget {K n a b c : ℝ} (hK : 0 ≤ K) (hn : 0 ≤ n)
    (_ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h : (n*a ≤ K ∧ n*b ≤ K ∧ n*c ≤ K) ∨
          (n*Real.sqrt n*a ≤ K ∧ b ≤ K ∧ n*Real.sqrt n*c ≤ K)) :
    n^3 * (a*b*c) ≤ K^3 := by
  rcases h with ⟨u,v,w⟩ | ⟨u,v,w⟩
  · calc
      _ = (n*a)*(n*b)*(n*c) := by ring
      _ ≤ K*K*K := mul_le_mul (mul_le_mul u v (by positivity) hK) w (by positivity) (by positivity)
      _ = K^3 := by ring
  · calc
      _ = n^2 * Real.sqrt n^2 * (a*b*c) := by rw [Real.sq_sqrt hn]; ring
      _ = (n*Real.sqrt n*a)*b*(n*Real.sqrt n*c) := by ring
      _ ≤ K*K*K := mul_le_mul (mul_le_mul u v hb hK) w (by positivity) (by positivity)
      _ = K^3 := by ring

theorem triangle_gain (u : Z→ℝ) (a : Z→X→ℝ) (b : Z→Y→ℝ) (c : Z→W→ℝ)
    (hu : ∀ z, 0 ≤ u z) (ha : ∀ z x, 0 ≤ a z x)
    (hb : ∀ z y, 0 ≤ b z y) (hc : ∀ z w, 0 ≤ c z w)
    (A : Z→X→Y→ℝ) (B : Z→Y→W→ℝ) (C : Z→X→W→ℝ)
    {K n : ℝ} (hK : 0 ≤ K) (hn : 0 ≤ n)
    (h : (n * size3 u a b A ≤ K ∧ n * size3 u b c B ≤ K ∧ n * size3 u a c C ≤ K) ∨
         (n * Real.sqrt n * size3 u a b A ≤ K ∧ size3 u b c B ≤ K ∧
          n * Real.sqrt n * size3 u a c C ≤ K)) :
    n * |tri3 u a b c A B C| ≤ K := by
  let x := fun z => u z * Sch (a z) (b z) (A z)
  let y := fun z => u z * Sch (b z) (c z) (B z)
  let w := fun z => u z * Sch (a z) (c z) (C z)
  let f := fun z => u z * ∑ i, a z i * ∑ j, b z j * ∑ k, c z k *
    (A z i j * B z j k * C z i k)
  have hx : ∀ z, 0 ≤ x z := fun z => mul_nonneg (hu z) (sch_nn ..)
  have hy : ∀ z, 0 ≤ y z := fun z => mul_nonneg (hu z) (sch_nn ..)
  have hw : ∀ z, 0 ≤ w z := fun z => mul_nonneg (hu z) (sch_nn ..)
  have hf (z : Z) : |f z|^3 ≤ x z * y z * w z := by
    have hh := sch_triangle (a z) (b z) (c z) (ha z) (hb z) (hc z)
      (A z) (B z) (fun k i => C z i k)
    rw [← sch_transpose (a z) (c z) (C z)] at hh
    unfold f x y w
    rw [abs_mul, abs_of_nonneg (hu z), mul_pow]
    exact (mul_le_mul_of_nonneg_left hh (pow_nonneg (hu z) 3)).trans_eq (by ring)
  apply le_of_pow_le_pow_left₀ (n := 3) (by decide) hK
  rw [mul_pow]
  refine (mul_le_mul_of_nonneg_left (sch_outer_three f x y w hx hy hw hf)
    (pow_nonneg hn 3)).trans ?_
  exact three_fold_budget hK hn (sum_nonneg fun z _ => hx z)
    (sum_nonneg fun z _ => hy z) (sum_nonneg fun z _ => hw z) h

def coin : Prob Bool :=
  ⟨fun _ => 1/2, fun _ => by norm_num, by rw [Fintype.sum_bool]; norm_num⟩
def signs (I : Type) [Fintype I] [DecidableEq I] : Prob (I → Bool) := Prob.pi (fun _ => coin)
def signSet {h m : ℕ} (e : (Fin h × Fin m) ↪ I) (j : Fin h → Fin m) :=
    Finset.univ.image (fun i => e (i,j i))
def signFn {h m : ℕ} (e : (Fin h × Fin m) ↪ I) (j : Fin h → Fin m) (o : I→Bool) : ℝ :=
    ∏ i ∈ signSet e j, if o i then (1:ℝ) else -1

private def sgn (b : Bool) : ℝ := if b then 1 else -1

omit [Fintype I] in
private theorem signSet_mem {h m : ℕ} (e : (Fin h × Fin m) ↪ I) (j : Fin h → Fin m)
    (i : Fin h) (l : Fin m) : e (i,l) ∈ signSet e j ↔ j i = l := by
  constructor
  · intro hx
    obtain ⟨k,_,hk⟩ := mem_image.mp hx
    have he : (k,j k) = (i,l) := e.injective hk
    have hki : k = i := congrArg Prod.fst he
    subst k
    exact congrArg Prod.snd he
  · rintro rfl
    exact mem_image_of_mem _ (mem_univ i)

private theorem signFn_prod {h m : ℕ} (e : (Fin h × Fin m) ↪ I) (j : Fin h → Fin m)
    (o : I → Bool) :
    signFn e j o = ∏ i, if i ∈ signSet e j then sgn (o i) else 1 := by
  rw [Finset.prod_ite_mem _ _ (fun i => sgn (o i)), univ_inter]
  rfl

theorem sign_orth {h m : ℕ} (e : (Fin h × Fin m) ↪ I) (j j' : Fin h → Fin m) :
    (signs I).avg (fun o => signFn e j o * signFn e j' o) = if j=j' then 1 else 0 := by
  let t := fun (k : Fin h → Fin m) (i : I) (v : Bool) =>
    if i ∈ signSet e k then sgn v else 1
  have he (o : I → Bool) :
      signFn e j o * signFn e j' o = ∏ i, t j i (o i) * t j' i (o i) := by
    rw [signFn_prod, signFn_prod, prod_mul_distrib]
  simp only [he, signs]
  rw [Prob.avg_pi_prod _ univ (fun i v => t j i v * t j' i v)]
  by_cases hj : j = j'
  · subst j'
    rw [ite_eq_left rfl]
    refine prod_eq_one fun i _ => ?_
    by_cases hx : i ∈ signSet e j <;>
      norm_num [Prob.avg, Fintype.sum_bool, coin, t, hx, sgn]
  · rw [ite_eq_right hj]
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hj
    apply prod_eq_zero (mem_univ (e (i,j i)))
    norm_num [Prob.avg, Fintype.sum_bool, coin, t, sgn, signSet_mem, Ne.symm hi]

omit [Fintype I] in
theorem sign_set_card {h m : ℕ} (e : (Fin h × Fin m) ↪ I) (j : Fin h → Fin m) :
    (signSet e j).card = h := by
  have hi : Function.Injective (fun i => e (i,j i)) :=
    fun _ _ he => congrArg Prod.fst (e.injective he)
  rw [signSet, card_image_of_injective _ hi, card_univ, Fintype.card_fin]

theorem sign_base {h m : ℕ} (I₀ : Finset I) (hc : I₀.card = h*m) :
    ∃ e : (Fin h × Fin m) ↪ I, Finset.univ.image e = I₀ := by
  have hcard : Fintype.card I₀ = h*m := by
    rw [Fintype.card_subtype, filter_mem_eq_inter, univ_inter, hc]
  let g : (Fin h × Fin m) ≃ ↥I₀ :=
    Fintype.equivOfCardEq (by rw [hcard, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin])
  refine ⟨g.toEmbedding.trans (Function.Embedding.subtype _), ?_⟩
  ext x
  constructor
  · rintro hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact (g i).property
  · intro hx
    obtain ⟨i,hi⟩ := g.surjective ⟨x,hx⟩
    exact mem_image.mpr ⟨i,mem_univ _,congrArg Subtype.val hi⟩

omit [Fintype I] in
private theorem signSet_sub {h m : ℕ} (e : (Fin h × Fin m) ↪ I) (j : Fin h → Fin m)
    (I₀ : Finset I) (he : univ.image e = I₀) : signSet e j ⊆ I₀ := by
  rintro x hx
  obtain ⟨i,_,rfl⟩ := mem_image.mp hx
  rw [← he]
  exact mem_image_of_mem e (mem_univ _)

omit [Fintype I] in
private theorem perm_subset (S T U : Finset I) (hs : S ⊆ U) (ht : T ⊆ U)
    (h : S.card = T.card) :
    ∃ σ : Equiv.Perm I, (∀ i, i ∉ U → σ i = i) ∧
      (∀ i, i ∈ U ↔ σ i ∈ U) ∧ (∀ i, i ∈ S ↔ σ i ∈ T) := by
  let p := fun i : U => (i:I) ∈ S
  let q := fun i : U => (i:I) ∈ T
  have hc : Fintype.card {i : U // p i} = Fintype.card {i : U // q i} := by
    let es : {i : U // p i} ≃ ↥S :=
      ⟨fun x => ⟨x.val.val,x.property⟩,fun x => ⟨⟨x.val,hs x.property⟩,x.property⟩,
        fun _ => rfl, fun _ => rfl⟩
    let et : {i : U // q i} ≃ ↥T :=
      ⟨fun x => ⟨x.val.val,x.property⟩,fun x => ⟨⟨x.val,ht x.property⟩,x.property⟩,
        fun _ => rfl, fun _ => rfl⟩
    rw [Fintype.card_congr es, Fintype.card_congr et]
    simpa using h
  let g := Fintype.equivOfCardEq hc
  let r : Equiv.Perm U := Equiv.extendSubtype (p := p) (q := q) g
  let σ : Equiv.Perm I := Equiv.Perm.subtypeCongr (p := fun i => i ∈ U) r (Equiv.refl _)
  have fixed (i : I) (hi : i ∉ U) : σ i = i := by
    unfold σ
    rw [Equiv.Perm.subtypeCongr.right_apply _ _ hi]
    rfl
  refine ⟨σ, fixed, ?_, ?_⟩
  · intro i
    by_cases hi : i ∈ U
    · have he : σ i = (r ⟨i,hi⟩ : U) := Equiv.Perm.subtypeCongr.left_apply _ _ hi
      rw [he]
      exact iff_of_true hi (r ⟨i,hi⟩).property
    · rw [fixed i hi]
  · intro i
    by_cases hi : i ∈ U
    · have he : σ i = (r ⟨i,hi⟩ : U) := Equiv.Perm.subtypeCongr.left_apply _ _ hi
      rw [he]
      change p ⟨i,hi⟩ ↔ q (r ⟨i,hi⟩)
      exact ⟨Equiv.extendSubtype_mem g _, fun hx =>
        Classical.byContradiction fun hnp => Equiv.extendSubtype_not_mem g _ hnp hx⟩
    · rw [fixed i hi]
      exact iff_of_false (fun his => hi (hs his)) (fun hit => hi (ht hit))

theorem sign_permute {h m : ℕ} (e : (Fin h × Fin m) ↪ I) (j : Fin h → Fin m)
    (I₀ S : Finset I) (he : Finset.univ.image e = I₀) (hs : S ⊆ I₀) (hc : S.card = h) :
    ∃ σ : Equiv.Perm I, (∀ i, i ∉ I₀ → σ i = i) ∧
      (∀ i, i ∈ I₀ ↔ σ i ∈ I₀) ∧ (∀ i, i ∈ signSet e j ↔ σ i ∈ S) := by
  have heq : signSet e j ⊆ I₀ := by
    rw [← univ_inter I₀]
    exact subset_inter (subset_univ _) (signSet_sub e j I₀ he)
  exact perm_subset _ _ _ heq hs ((sign_set_card e j).trans hc.symm)

theorem sign_coeff {h m : ℕ} (e : (Fin h × Fin m) ↪ I) (j : Fin h → Fin m)
    (I₀ : Finset I) (he : Finset.univ.image e = I₀) (K : ℝ) (V : I → ℝ) :
    (signs I).avg (fun o => signFn e j o * (K * ∏ i ∈ I₀, if o i then V i else 1)) =
    K * (∏ i ∈ signSet e j, (V i - 1)/2) * (∏ i ∈ I₀ \ signSet e j, (V i + 1)/2) := by
  let S := signSet e j
  have hS : S ⊆ I₀ := signSet_sub e j I₀ he
  let t := fun (i : I) (b : Bool) =>
    (if i ∈ S then sgn b else 1) * (if b then V i else 1)
  have heq (o : I → Bool) :
      signFn e j o * (K * ∏ i ∈ I₀, if o i then V i else 1) =
        K * ∏ i ∈ I₀, t i (o i) := by
    unfold t
    rw [prod_mul_distrib, prod_ite_mem I₀ S (fun i => sgn (o i)), inter_eq_right.mpr hS,
      mul_left_comm]
    rfl
  simp only [heq, Prob.avg_const_mul]
  rw [signs, Prob.avg_pi_prod _ I₀ t, ← prod_sdiff hS]
  have left : (∏ i ∈ S, coin.avg (t i)) = ∏ i ∈ S, (V i-1)/2 := by
    refine prod_congr rfl fun i hi => ?_
    simp [Prob.avg,coin,t,hi,sgn]
    ring
  have right : (∏ i ∈ I₀ \ S, coin.avg (t i)) = ∏ i ∈ I₀ \ S, (V i+1)/2 := by
    refine prod_congr rfl fun i hi => ?_
    simp [Prob.avg,coin,t,(mem_sdiff.mp hi).2]
    ring
  rw [left,right]
  unfold S
  ring

theorem sign_coeff_perm {h m : ℕ} (e : (Fin h × Fin m) ↪ I) (j : Fin h → Fin m)
    (I₀ S : Finset I) (he : Finset.univ.image e = I₀) (hs : S ⊆ I₀) (hc : S.card = h) :
    ∃ σ : Equiv.Perm I, (∀ i, i ∉ I₀ → σ i = i) ∧
      (∀ i, i ∈ I₀ ↔ σ i ∈ I₀) ∧ ∀ (K : ℝ) (V : I → ℝ),
      (signs I).avg (fun o => signFn e j o * (K * ∏ i ∈ I₀, if o i then V i else 1)) =
      K * (∏ i ∈ S, (V (σ i) - 1)/2) * (∏ i ∈ I₀ \ S, (V (σ i) + 1)/2) := by
  obtain ⟨r,hr,hi,hj⟩ := sign_permute e j I₀ S he hs hc
  have hi' (i : I) : i ∈ I₀ ↔ r.symm i ∈ I₀ := by simpa using (hi (r.symm i)).symm
  have hj' (i : I) : i ∈ S ↔ r.symm i ∈ signSet e j := by simpa using (hj (r.symm i)).symm
  refine ⟨r.symm,fun i h => r.symm_apply_eq.mpr (hr i h).symm,hi',?_⟩
  intro K V
  rw [sign_coeff e j I₀ he]
  have first : (∏ i ∈ S, (V (r.symm i)-1)/2) = ∏ i ∈ signSet e j, (V i-1)/2 :=
    Finset.prod_equiv r.symm hj' fun _ _ => rfl
  have last : (∏ i ∈ I₀ \ S, (V (r.symm i)+1)/2) = ∏ i ∈ I₀ \ signSet e j, (V i+1)/2 :=
    Finset.prod_equiv (s := I₀ \ S) (t := I₀ \ signSet e j) r.symm
      (fun i => by simp only [Finset.mem_sdiff, ← hi' i, ← hj' i]) fun _ _ => rfl
  rw [first,last]

end Count
end R3

end

noncomputable section
open scoped Classical
open Finset Filter
namespace R3.Count
variable {I V : Type} [DecidableEq I]

def core (K F : Fac I V) (E T : Finset (Finset I)) (i : I)
    (A B C : Finset I) (x : I → V) (w : V) : ℝ :=
  arms K F E T i A x w * arms K F E T i B x w * arms K F E T i C x w

def two (K F : Fac I V) (E T : Finset (Finset I)) (i : I)
    (A B C : Finset I) (j : Fin 2) (x : I → V) (w : V) : ℝ :=
  ![arms K F E T i B x w * bridge F T i A B x w,
    arms K F E T i C x w * bridge F T i A C x w] j

def three (F : Fac I V) (T : Finset (Finset I)) (i : I)
    (A B C : Finset I) (j : Fin 3) (x : I → V) (w : V) : ℝ :=
  ![bridge F T i A B x w,bridge F T i B C x w,bridge F T i A C x w] j

variable [Fintype I] [Fintype V]

def leaf (ν : I → Prob V) (K F : Fac I V) (E T : Finset (Finset I))
    (S : Finset I) (x : I → V) : ℝ := (Prob.pi ν).w x * view K F E T S x

variable {q : ℕ}

def centered (π : Prob V) (u : (I → V) → V → ℝ)
    (v : Fin q → (I → V) → V → ℝ) (x : I → V) : ℝ :=
  π.avg (fun w => u x w * ∏ j, (v j x w - 1))

def smoothed (π : Prob V) (u : (I → V) → V → ℝ)
    (v : Fin q → (I → V) → V → ℝ) (j : Fin q) (x : I → V) : ℝ :=
  π.avg (fun w => u x w * ((v j x w + 1)/2))

def Moment (π : Prob V) (μ : (I → V) → ℝ) (u : (I → V) → V → ℝ)
    (v : Fin q → (I → V) → V → ℝ) (h : ℕ) (b : ℝ) : Prop :=
  ∀ m : ℕ, 1 ≤ m → m ≤ ⌈1/b⌉₊ →
    (∑ x, μ x * ((centered π u v x / 2^q)^h *
      ∏ j, smoothed π u v j x ^ (h*(m-1)))) ≤
        Real.exp (2*h) * (1/(m:ℝ))^h

end R3.Count

end

/-! Doubling a set of positions while preserving simple scopes and all
one-sided upper tests. See Hexagon 2612.02598v2, sections 2.1 and 2.2. -/
noncomputable section
open scoped Classical
open Finset Filter
namespace R3.Count

variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V] [Nonempty V]
  {P : Budget} {ν : I → Prob V} {K F : Fac I V} {S : Finset I}
  {E T : Finset (Finset I)}

section Scopes
omit [Fintype I]

private lemma twin_fst (l : I → I × Bool) (hl : ∀ i, (l i).1 = i) (e : Finset I) :
    (e.image l).image Prod.fst = e := by
  rw [image_image,show Prod.fst ∘ l = id from funext hl,image_id]

private lemma inj_fst (l : I → I × Bool) (hl : ∀ i, (l i).1 = i) (e : Finset I) :
    Set.InjOn (Prod.fst : I × Bool → I) (e.image l) := by
  rintro u hu v hv huv
  obtain ⟨i,_,rfl⟩ := mem_image.mp hu
  obtain ⟨j,_,rfl⟩ := mem_image.mp hv
  exact congrArg l ((hl i).symm.trans (huv.trans (hl j)))

private lemma twin_mem {C : Finset I} {e : Finset (I × Bool)} (he : e ∈ twin C E) :
    e.image Prod.fst ∈ E ∧ Set.InjOn (Prod.fst : I × Bool → I) e := by
  rcases mem_union.mp he with h|h <;> obtain ⟨f,hf,rfl⟩ := mem_image.mp h
  · exact ⟨by rwa [twin_fst left (fun _ => rfl)], inj_fst left (fun _ => rfl) _⟩
  · exact ⟨by rwa [twin_fst (right C) (fun _ => rfl)], inj_fst (right C) (fun _ => rfl) _⟩

private lemma twin_card_sub (C : Finset I) {m : ℕ} (h : E ⊆ S.powersetCard m) :
    twin C E ⊆ (doubled C S).powersetCard m := by
  intro e he
  obtain ⟨ho,hinj⟩ := twin_mem he
  obtain ⟨_,hc⟩ := mem_powersetCard.mp (h ho)
  refine mem_powersetCard.mpr ⟨?_,(card_image_of_injOn hinj).symm.trans hc⟩
  rcases mem_union.mp he with h'|h' <;> obtain ⟨f,hf,rfl⟩ := mem_image.mp h'
  · exact (image_mono left (mem_powersetCard.mp (h hf)).1).trans subset_union_left
  · exact (image_mono (right C) (mem_powersetCard.mp (h hf)).1).trans subset_union_right

private lemma twin_scopes (h : SimpleScopes E T) (C : Finset I) :
    SimpleScopes (twin C E) (twin C T) := by
  have him (l : I → I × Bool) (hl : ∀ i, (l i).1 = i) :
      SimpleScopes (E.image (Finset.image l)) (T.image (Finset.image l)) :=
    h.image l (fun _ _ => (show Function.LeftInverse Prod.fst l from hl).injective.injOn)
      (fun _ _ => (show Function.LeftInverse Prod.fst l from hl).injective.injOn)
  have h₁ := him left (fun _ => rfl)
  have h₂ := him (right C) (fun _ => rfl)
  constructor
  · intro e he
    exact (mem_union.mp he).elim (h₁.1 e) (h₂.1 e)
  · intro e he
    rcases mem_union.mp he with hm|hm
    · exact ⟨(h₁.2 e hm).1,(h₁.2 e hm).2.trans subset_union_left⟩
    · exact ⟨(h₂.2 e hm).1,(h₂.2 e hm).2.trans subset_union_right⟩

theorem card_twin (C : Finset I) (E : Finset (Finset I)) :
    (twin C E).card ≤ 2*E.card := by
  rw [twin,two_mul]
  exact (card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)

end Scopes

theorem Legal.twin (h : Legal P ν K F S E T) (C : Finset I) :
    Legal P (ν ∘ (Prod.fst : I × Bool → I)) (relabelFac Prod.fst K) (relabelFac Prod.fst F)
      (doubled C S) (Count.twin C E) (Count.twin C T) := by
  refine ⟨twin_scopes h.scope C, twin_card_sub C h.edges, twin_card_sub C h.faces,
    h.capK.relabel _ _ (fun _ he => (twin_mem he).1),
    h.capF.relabel _ _ (fun _ he => (twin_mem he).1),?_,?_⟩
  · intro e he
    obtain ⟨hm,hi⟩ := twin_mem he
    exact (h.ku _ hm).relabel hi (h.capK _ hm).1
  · intro f hf
    obtain ⟨hm,hi⟩ := twin_mem hf
    exact (h.fu _ hm).relabel hi
      (fun _ he => (h.capK _ ((h.scope.2 _ hm).2 he)).1) (h.capF _ hm).1

section Twins
omit [Fintype I] [Fintype V]

omit [DecidableEq I] in
private lemma incident_of {C f : Finset I} :
    f ∈ incident E C ↔ f ∈ E ∧ ¬Disjoint f C := by
  exact mem_filter

private lemma incident_twin (C : Finset I) (E : Finset (Finset I)) :
    twin C E = E.image (Finset.image left) ∪ (incident E C).image (Finset.image (right C)) := by
  apply Finset.Subset.antisymm
  · intro e he
    rcases mem_union.mp he with hm|hm
    · exact mem_union_left _ hm
    · obtain ⟨f,hf,rfl⟩ := mem_image.mp hm
      by_cases hd : Disjoint f C
      · refine mem_union_left _ (mem_image.mpr ⟨f,hf,image_congr ?_⟩)
        intro i hi
        simp [left,right,Finset.disjoint_left.mp hd hi]
      · exact mem_union_right _ (mem_image_of_mem _ (incident_of.mpr ⟨hf,hd⟩))
  · exact union_subset_union (Finset.Subset.refl _)
      (image_mono _ (fun _ h => (incident_of.mp h).1))

private lemma incident_disjoint (C : Finset I) (E : Finset (Finset I)) :
    Disjoint (E.image (Finset.image left)) ((incident E C).image (Finset.image (right C))) := by
  rw [Finset.disjoint_left]
  intro e he he'
  obtain ⟨f,hf,rfl⟩ := mem_image.mp he'
  obtain ⟨i,hi,hic⟩ := Finset.not_disjoint_iff.mp (incident_of.mp hf).2
  obtain ⟨g,_,hg⟩ := mem_image.mp he
  have hmem := mem_image_of_mem (right C) hi
  rw [← hg] at hmem
  obtain ⟨j,_,hj⟩ := mem_image.mp hmem
  have hh := congrArg Prod.snd hj
  simp [left,right,hic] at hh

private lemma lift_component (l : I → I × Bool) (hl : ∀ i, (l i).1 = i)
    {K : Fac I V} (hk : ∀ e ∈ E, Depends e (K e)) (x : I × Bool → V) :
    mulF (relabelFac Prod.fst K) (E.image (Finset.image l)) x = mulF K E (x ∘ l) := by
  have hinj : Function.Injective (Finset.image l) :=
    (show Function.LeftInverse (Finset.image Prod.fst) (Finset.image l) from twin_fst l hl).injective
  rw [mulF,mulF,prod_image hinj.injOn]
  apply prod_congr rfl
  intro e he
  have hh : Depends ((e.image l).image Prod.fst) (K ((e.image l).image Prod.fst)) := by
    rw [twin_fst l hl]
    exact hk _ he
  have hp : ∀ j ∈ e.image l, (x ∘ l) j.1 = x j := by
    intro j hj
    obtain ⟨i,_,rfl⟩ := mem_image.mp hj
    rw [Function.comp_apply, hl]
  rw [relabel_eq hh (inj_fst l hl e) x (x ∘ l) hp, twin_fst l hl]

private lemma twin_mulF (hk : ∀ e ∈ E, Depends e (K e)) (C : Finset I) (x : I × Bool → V) :
    mulF (relabelFac Prod.fst K) (twin C E) x =
      mulF K E (x ∘ left) * mulF K (incident E C) (x ∘ right C) := by
  rw [incident_twin, mulF, prod_union (incident_disjoint C E)]
  exact congrArg₂ (· * ·) (lift_component left (fun _ => rfl) hk x)
    (lift_component (right C) (fun _ => rfl) (fun _ he => hk _ (incident_of.mp he).1) x)

end Twins

theorem vw_twin (h : Legal P ν K F S E T) {A B : Finset (Finset I)}
    (ha : A ⊆ E) (hb : B ⊆ T) (C : Finset I) (x : I × Bool → V) :
    vw (relabelFac Prod.fst K) (relabelFac Prod.fst F) (twin C A) (twin C B) x =
      vw K F A B (x ∘ left) * vw K F (incident A C) (incident B C) (x ∘ right C) := by
  have he (e) (hem : e ∈ A) := (h.capK e (ha hem)).1
  have ht (f) (hfm : f ∈ B) := (h.capF f (hb hfm)).1
  unfold vw
  rw [twin_mulF he,twin_mulF ht]
  ring

theorem Probe.avg {α : Type} [Fintype α] {A : Prob α} {X : α → I → V}
    (hp : Probe A X ν S) {h : (I → V) → ℝ} (hh : Depends S h) :
    A.avg (fun x => h (X x)) = (Prob.pi ν).avg h := by
  let ext (z : S → V) (i : I) := if hi : i ∈ S then z ⟨i,hi⟩ else Classical.arbitrary V
  have hv (z : S → V) (i : S) : ext z i = z i := by simp [ext,i.property]
  let Y (x : α) (i : S) := X x i
  have he (z : S → V) : (A.map Y).w z = ((Prob.pi ν).res S).w z := by
    let u (i : I) (v : V) := if v = ext z i then (1:ℝ) else 0
    have htest {β : Type} (g : β → I → V) (x : β) :
        (@ite ℝ ((fun i : S => g x i) = z) (Classical.propDecidable _) 1 0) = ∏ i ∈ S, u i (g x i) := by
      split
      next he =>
        symm
        apply prod_eq_one
        intro i hi
        have hzx := (congrFun he ⟨i,hi⟩).trans (hv z ⟨i,hi⟩).symm
        exact ite_eq_left hzx
      next he =>
        obtain ⟨i,hneq⟩ := Function.ne_iff.mp he
        symm
        exact prod_eq_zero i.property (ite_eq_right (fun hc => hneq (hc.trans (hv z i))))
    rw [Prob.map_w, Prob.res, Prob.map_w, Prob.mass, Prob.mass]
    refine Eq.trans ?_ ((hp u).trans ((Prob.avg_pi_prod ν S u).symm.trans ?_))
    · exact congrArg A.avg (funext (htest X))
    · exact congrArg (Prob.pi ν).avg (funext fun x => (htest (fun w : I → V => w) x).symm)
  let H (z : S → V) := h (ext z)
  have e (x : I → V) : H (fun i : S => x i) = h x :=
    hh _ _ (fun i hi => hv (fun j : S => x j) ⟨i,hi⟩)
  have e' (x : α) : H (Y x) = h (X x) := e (X x)
  have eq : (A.map Y).avg H = ((Prob.pi ν).res S).avg H := by simp only [Prob.avg,he]
  rw [Prob.res,Prob.avg_map,Prob.avg_map] at eq
  simpa only [e,e'] using eq

end R3.Count

end

noncomputable section
open scoped Classical
open Finset Filter
namespace R3.Count
variable {X V J : Type} [Fintype X] [Fintype V] [Fintype J] [DecidableEq J]

def centerLaw (J : Type) [Fintype J] [DecidableEq J] (π : Prob V) (μ : Prob X) :=
  (Prob.pi (fun _ : J => π)).prod μ

def outSize (π : Prob V) (μ : Prob X) (a b : X → ℝ) (k : X → X → ℝ)
    (u v : X → V → ℝ) (g : X → X → V → ℝ) (D : Finset J) : ℝ :=
  size3 (centerLaw J π μ).w
    (fun z x => a x * ∏ i, u x (z.1 i)) (fun z y => b y * ∏ i, v y (z.1 i))
    (fun z x y => k x y * ∏ i ∈ D, g x y (z.1 i))

def rowSize (π : Prob V) (μ : Prob X) (a b : X → ℝ) (k : X → X → ℝ)
    (u : X → V → ℝ) (g : X → X → V → ℝ) (D : Finset J) : ℝ :=
  size3 a (fun x z => (centerLaw J π μ).w z * ∏ i, u x (z.1 i))
    (fun x y => b y * k x y) (fun x z y => ∏ i ∈ D, g x y (z.1 i))

def plainSize (a b c : X → ℝ) (k l m : X → X → ℝ) : ℝ :=
  size3 a (fun x y => b y * k x y) (fun x z => c z * m x z) (fun _ => l)

abbrev index (q h m : ℕ) := Fin (h+q*(h*(m-1)))

def pulse2 (π : Prob V) (u : V → ℝ) (g t : V → ℝ) (h m : ℕ) : ℝ :=
  (π.avg (fun w => u w * ((g w - 1)*(t w - 1))) / 2^2)^h *
    (π.avg (fun w => u w*((g w + 1)/2))^(h*(m-1)) *
     π.avg (fun w => u w*((t w + 1)/2))^(h*(m-1)))

def pulse3 (π : Prob V) (u v w : V → ℝ) (g l t : V → ℝ) (h m : ℕ) : ℝ :=
  (π.avg (fun r => u r*v r*w r * ((g r - 1)*((l r - 1)*(t r - 1)))) / 2^3)^h *
    (π.avg (fun r => u r*v r*w r*((g r + 1)/2))^(h*(m-1)) *
     (π.avg (fun r => u r*v r*w r*((l r + 1)/2))^(h*(m-1)) *
      π.avg (fun r => u r*v r*w r*((t r + 1)/2))^(h*(m-1))))

end R3.Count

end

/- Weighted bipartite kernels obtained by grouping independent coordinates.
The two groups can be copied separately and the exterior measure is unchanged.
See Section 2.2 of Hexagon 2612.02598v2. -/
noncomputable section
open scoped Classical
open Finset Filter
namespace R3.Count

section
variable {I V : Type} [DecidableEq I]

def hits (R e : Finset I) : Bool := decide (¬Disjoint e R)

def select (R C : Finset I) (a b : Bool) (E : Finset (Finset I)) :=
  E.filter (fun e => hits R e = a ∧ hits C e = b)

def piece (K F : Fac I V) (E T : Finset (Finset I)) (R C : Finset I)
    (a b : Bool) : (I → V) → ℝ :=
  vw K F (select R C a b E) (select R C a b T)

theorem mem_select {R C : Finset I} {a b : Bool} {E : Finset (Finset I)} {e : Finset I} :
    e ∈ select R C a b E ↔ e ∈ E ∧ hits R e = a ∧ hits C e = b := mem_filter

theorem hits_pos {R e : Finset I} : hits R e = true ↔ ¬Disjoint e R := by simp [hits]
theorem hits_neg {R e : Finset I} : hits R e = false ↔ Disjoint e R := by simp [hits]

theorem select_flip (R C : Finset I) (a b : Bool) (E : Finset (Finset I)) :
    select R C a b E = select C R b a E := by
  ext
  simp only [mem_select,and_comm]

theorem piece_flip (K F : Fac I V) (E T : Finset (Finset I)) (R C : Finset I)
    (a b : Bool) : piece K F E T R C a b = piece K F E T C R b a := by
  unfold piece
  rw [select_flip R C a b E, select_flip R C a b T]

private lemma partition_product (R C : Finset I) (E : Finset (Finset I)) (K : Fac I V) (x : I → V) :
    mulF K E x = mulF K (select R C false false E) x * mulF K (select R C true false E) x *
      mulF K (select R C false true E) x * mulF K (select R C true true E) x := by
  classical
  let split (E : Finset (Finset I)) (A : Finset I) := E.filter (fun e => hits A e = false)
  let other (E : Finset (Finset I)) (A : Finset I) := E.filter (fun e => hits A e = true)
  have aux (E : Finset (Finset I)) (A : Finset I) :
      mulF K E x = mulF K (split E A) x * mulF K (other E A) x := by
    unfold mulF split other
    symm
    simpa using prod_filter_mul_prod_filter_not E (fun e => hits A e = false) (fun e => K e x)
  rw [aux E R,aux (split E R) C,aux (other E R) C]
  simp only [split,other,filter_filter,select]
  ring

theorem pieces (K F : Fac I V) (E T : Finset (Finset I)) (R C : Finset I) (x : I → V) :
    vw K F E T x =
      piece K F E T R C false false x * piece K F E T R C true false x *
      piece K F E T R C false true x * piece K F E T R C true true x := by
  unfold piece vw
  rw [partition_product R C E K x, partition_product R C T F x]
  ring

private lemma inj_doubled (C S : Finset I) (i : I) :
    left i ∈ doubled C S ↔ i ∈ S := by
  constructor
  · intro h
    rcases mem_union.mp h with h|h
    · obtain ⟨j,hj,he⟩ := mem_image.mp h
      exact (show j=i from congrArg Prod.fst he) ▸ hj
    · obtain ⟨j,hj,he⟩ := mem_image.mp h
      exact (show j=i from congrArg Prod.fst he) ▸ hj
  · exact fun h => mem_union_left _ (mem_image_of_mem left h)

private lemma inj_doubled' (C S : Finset I) (i : I) :
    right C i ∈ doubled C S ↔ i ∈ S := by
  constructor
  · intro h
    rcases mem_union.mp h with h|h
    · obtain ⟨j,hj,he⟩ := mem_image.mp h
      exact (show j=i from congrArg Prod.fst he) ▸ hj
    · obtain ⟨j,hj,he⟩ := mem_image.mp h
      exact (show j=i from congrArg Prod.fst he) ▸ hj
  · exact fun h => mem_union_right _ (mem_image_of_mem (right C) h)

private lemma hits_image (C S : Finset I) (f : I → I × Bool)
    (hf : ∀ i, f i ∈ doubled C S ↔ i ∈ S) (e : Finset I) :
    hits (doubled C S) (e.image f) = hits S e := by
  have hd : Disjoint (e.image f) (doubled C S) ↔ Disjoint e S := by
    simp only [disjoint_left]
    constructor
    · exact fun h i hi hi' => h (mem_image_of_mem f hi) ((hf i).mpr hi')
    · intro h j hj hj'
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
      exact h hi ((hf i).mp hj')
  simp [hits,hd]

theorem select_twin (R C : Finset I) (a b : Bool) (E : Finset (Finset I)) :
    select (doubled C R) (doubled C C) a b (twin C E) =
      twin C (select R C a b E) := by
  unfold select twin
  rw [filter_union,filter_image,filter_image]
  simp only [hits_image _ _ _ (inj_doubled _ _),hits_image _ _ _ (inj_doubled' _ _)]

theorem part_incident (R C : Finset I) (a b : Bool) (E : Finset (Finset I)) :
    incident (select R C a b E) C = if b then select R C a b E else ∅ := by
  cases b
  · ext
    simp [incident,mem_select,← hits_pos]
  · ext
    simp [incident,mem_select,← hits_pos]

omit [DecidableEq I] in
theorem dep_vw {S : Finset I} {E T : Finset (Finset I)} {K F : Fac I V}
    {L D : ℝ} (he : E ⊆ pairs S) (ht : T ⊆ triples S)
    (hK : BoundedFac K E L) (hF : BoundedFac F T D) :
    Depends S (vw K F E T) := by
  intro x y h
  unfold vw mulF
  congr 1
  · refine prod_congr rfl fun e h' => (hK e h').1 x y ?_
    exact fun i hi => h i ((mem_powersetCard.mp (he h')).1 hi)
  · refine prod_congr rfl fun f h' => (hF f h').1 x y ?_
    exact fun i hi => h i ((mem_powersetCard.mp (ht h')).1 hi)

end

structure BoxLaw (Z X Y : Type) [Fintype Z] [Fintype X] [Fintype Y] where
  oz : Prob Z
  ox : Prob X
  oy : Prob Y
  u : Z → ℝ
  a : Z → X → ℝ
  b : Z → Y → ℝ
  W : Z → X → Y → ℝ

namespace BoxLaw
variable {Z X Y : Type} [Fintype Z] [Fintype X] [Fintype Y]

def mu (b : BoxLaw Z X Y) (z : Z) := b.oz.w z * b.u z
def r (b : BoxLaw Z X Y) (z : Z) (x : X) := b.ox.w x * b.a z x
def c (b : BoxLaw Z X Y) (z : Z) (y : Y) := b.oy.w y * b.b z y

def law (b : BoxLaw Z X Y) := b.oz.prod (b.ox.prod b.oy)

def mass (b : BoxLaw Z X Y) : ℝ :=
  ∑ z, b.mu z * ∑ x, b.r z x * ∑ y, b.c z y * b.W z x y

def size (b : BoxLaw Z X Y) : ℝ :=
  ∑ z, b.mu z * Sch (b.r z) (b.c z) (b.W z)

def flip (b : BoxLaw Z X Y) : BoxLaw Z Y X :=
  ⟨b.oz,b.oy,b.ox,b.u,b.b,b.a,fun z y x => b.W z x y⟩

def dup (b : BoxLaw Z X Y) : BoxLaw Z X (Y × Y) :=
  ⟨b.oz,b.ox,b.oy.prod b.oy,b.u,b.a,fun z y => b.b z y.1 * b.b z y.2,
    fun z x y => b.W z x y.1 * b.W z x y.2⟩

def cost (b : BoxLaw Z X Y) (z : Z) (x : X) (y : Y) (i j : Bool) : ℝ :=
  match i,j with
  | false,false => b.u z
  | true,false => b.a z x
  | false,true => b.b z y
  | true,true => b.W z x y

theorem mass_eq (b : BoxLaw Z X Y) :
    b.mass = b.law.avg (fun z => b.u z.1 * b.a z.1 z.2.1 * b.b z.1 z.2.2 *
      b.W z.1 z.2.1 z.2.2) := by
  unfold law mass mu c r
  simp only [Prob.avg_prod]
  simp only [Prob.avg,mul_sum]
  apply sum_congr rfl
  intro z _
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  ring

end BoxLaw

structure Diagram {Z X Y : Type} [Fintype Z] [Fintype X] [Fintype Y]
    (P : Budget) (b : BoxLaw Z X Y) (I V : Type) [Fintype I] [DecidableEq I]
    [Fintype V] [Nonempty V] where
  ν : I → Prob V
  K : Fac I V
  F : Fac I V
  S : Finset I
  E : Finset (Finset I)
  T : Finset (Finset I)
  R : Finset I
  C : Finset I
  disj : Disjoint R C
  adm : Legal P ν K F S E T
  draw : Z → X → Y → I → V
  independent : Probe b.law (fun z => draw z.1 z.2.1 z.2.2) ν S
  rows : ∀ i ∈ R, ∀ z z' x y y', draw z x y i = draw z' x y' i
  cols : ∀ i ∈ C, ∀ z z' x x' y, draw z x y i = draw z' x' y i
  rest : ∀ i, i ∉ R → i ∉ C → ∀ z x x' y y', draw z x y i = draw z x' y' i
  wt : ∀ z x y a d, piece K F E T R C a d (draw z x y) = b.cost z x y a d

end R3.Count

end
