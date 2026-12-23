import Mathlib
import Conjectures.Bsd.ClosureSeedPlace
/- SPDX-License-Identifier: Apache-2.0 -/
/-
Ported from the Apache-2.0 sources
OAI/NumberTheory/RankCircuits/{SPD,Frames}/*.lean,
OAI/NumberTheory/RankCircuits/Place/{Basic,Weak,Product,Trace,Divisor,Lattice,Frame,Complete,API}.lean,
OAI/NumberTheory/RankCircuits/Analytic/Hartley.lean and OAI/Algebra/Order/MultiplicationBounds.lean.
-/
noncomputable section
namespace Conjectures.Goldbach.BsdClosurePlaceCompleteApproxAux
open Matrix
structure SPD (n : Type*) where
  mat : Matrix n n ℝ
  posDef : mat.PosDef
theorem SPD.ext {n : Type*} {p q : SPD n} (h : p.mat = q.mat) : p = q := by
  cases p; cases q; cases h; rfl
namespace SPD
variable {n : Type*}
section
variable (p : SPD n)
theorem transpose : p.matᵀ = p.mat := by
  simpa using p.posDef.isHermitian.eq
theorem symm (i j : n) : p.mat i j = p.mat j i := by
  exact congr($p.transpose j i)
end
section
variable [Fintype n] (p : SPD n)
def eval (x : n → ℝ) : ℝ := x ⬝ᵥ p.mat *ᵥ x
theorem eval_pos {x : n → ℝ} (h : x ≠ 0) : 0 < p.eval x := by
  simpa [eval] using p.posDef.dotProduct_mulVec_pos h
theorem eval_nonneg (x : n → ℝ) : 0 ≤ p.eval x := by
  simpa [eval] using p.posDef.posSemidef.dotProduct_mulVec_nonneg x
@[simp] theorem eval_zero : p.eval 0 = 0 := by simp [eval]
@[simp] theorem eval_neg (x : n → ℝ) : p.eval (-x) = p.eval x := by simp [eval, mulVec_neg]
theorem eval_smul (a : ℝ) (x : n → ℝ) : p.eval (a • x) = a ^ 2 * p.eval x := by
  simp [eval, mulVec_smul, dotProduct_smul, smul_dotProduct, sq, mul_assoc]
theorem dot_swap (x y : n → ℝ) : x ⬝ᵥ p.mat *ᵥ y = y ⬝ᵥ p.mat *ᵥ x := by
  rw [dotProduct_mulVec, ← mulVec_transpose, transpose, dotProduct_comm]
theorem eval_add (x y : n → ℝ) :
    p.eval (x + y) = p.eval x + p.eval y + 2 * (x ⬝ᵥ p.mat *ᵥ y) := by
  simp only [eval, add_dotProduct, dotProduct_add, mulVec_add, dot_swap p y x]
  ring
@[simp] theorem eval_single [DecidableEq n] (i : n) :
    p.eval (Pi.single i 1) = p.mat i i := by simp [eval]
theorem ext_eval {p q : SPD n} (h : ∀ x, p.eval x = q.eval x) : p = q := by
  classical
  apply SPD.ext
  ext i j
  have e := h (Pi.single i 1 + Pi.single j 1)
  rw [eval_add, eval_add, h, h] at e
  simpa using e
end
section
variable [DecidableEq n]
instance : One (SPD n) := ⟨1, PosDef.one⟩
instance : Inhabited (SPD n) := ⟨1⟩
@[simp] theorem mat_one : (1 : SPD n).mat = 1 := rfl
@[simp] theorem eval_one [Fintype n] (x : n → ℝ) : (1 : SPD n).eval x = x ⬝ᵥ x := by
  simp [eval]
def diagE (a : n → ℝ) : SPD n :=
  ⟨diagonal (fun i => Real.exp (a i)), PosDef.diagonal fun _ => Real.exp_pos _⟩
theorem mat_diagE (a : n → ℝ) :
    (diagE a).mat = diagonal (fun i => Real.exp (a i)) := rfl
@[simp] theorem diagE_zero : diagE (0 : n → ℝ) = 1 := by
  apply SPD.ext; ext i j
  simp [mat_diagE, diagonal_apply, Matrix.one_apply]
theorem eval_diagE [Fintype n] (a x : n → ℝ) :
    (diagE a).eval x = ∑ i, Real.exp (a i) * x i ^ 2 := by
  simp only [eval, mat_diagE, dotProduct, mulVec_diagonal]
  exact Finset.sum_congr rfl fun _ _ => by ring
end
variable [Fintype n] [DecidableEq n] (p : SPD n)
def gl : GL n ℝ := p.posDef.isUnit.unit
@[simp] theorem val_gl : p.gl.val = p.mat := rfl
theorem gl_injective : Function.Injective (gl (n := n)) := by
  intro p q h
  change p.gl = q.gl at h
  exact SPD.ext (congr(($h).val))
@[simp] theorem star_gl : star p.gl = p.gl :=
  Units.ext p.posDef.isHermitian.eq
@[simp] theorem gl_one : (1 : SPD n).gl = 1 := Units.ext rfl
theorem val_star (g : GL n ℝ) : (star g).val = g.valᵀ :=
  conjTranspose_eq_transpose_of_trivial _
def pull (g : GL n ℝ) : SPD n :=
  ⟨g.valᵀ * p.mat * g.val, by
    rw [← conjTranspose_eq_transpose_of_trivial, ← star_eq_conjTranspose]
    exact (Matrix.IsUnit.posDef_star_left_conjugate_iff g.isUnit).mpr p.posDef⟩
theorem mat_pull (g : GL n ℝ) : (p.pull g).mat = g.valᵀ * p.mat * g.val := rfl
theorem gl_pull (g : GL n ℝ) : (p.pull g).gl = star g * p.gl * g := by
  apply Units.ext
  rw [val_gl, mat_pull, Units.val_mul, Units.val_mul, val_star, val_gl]
theorem eval_pull (g : GL n ℝ) (x : n → ℝ) :
    (p.pull g).eval x = p.eval (g.val *ᵥ x) := by
  rw [eval, eval, mat_pull, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec,
    vecMul_transpose]
@[simp] theorem pull_one : p.pull 1 = p := by
  apply gl_injective
  simp [gl_pull]
theorem pull_pull (g h : GL n ℝ) : (p.pull g).pull h = p.pull (g * h) := by
  apply gl_injective
  simp [gl_pull, mul_assoc]
@[simp] theorem pull_inv_cancel (g : GL n ℝ) : (p.pull g).pull g⁻¹ = p := by simp [pull_pull]
@[simp] theorem inv_pull_cancel (g : GL n ℝ) : (p.pull g⁻¹).pull g = p := by simp [pull_pull]
instance : Inv (SPD n) := ⟨fun p => ⟨_, p.posDef.inv⟩⟩
theorem mat_inv : p⁻¹.mat = p.mat⁻¹ := rfl
@[simp] theorem gl_inv : p⁻¹.gl = p.gl⁻¹ :=
  Units.ext (GeneralLinearGroup.coe_inv p.gl).symm
instance : InvolutiveInv (SPD n) where
  inv_inv _ := gl_injective (by simp)
theorem inv_pull (g : GL n ℝ) : (p.pull g)⁻¹ = p⁻¹.pull (star g⁻¹) :=
  gl_injective (by simp [gl_pull, star_inv, mul_assoc])
theorem gl_diagE_add (a b : n → ℝ) :
    (diagE (a + b)).gl = (diagE a).gl * (diagE b).gl := by
  apply Units.ext
  simp [mat_diagE, Real.exp_add, diagonal_mul_diagonal]
theorem inv_diagE (a : n → ℝ) : (diagE a)⁻¹ = diagE (-a) :=
  gl_injective (by rw [gl_inv, inv_eq_iff_mul_eq_one, ← gl_diagE_add]; simp)
def flat (g : GL n ℝ) (a : n → ℝ) : SPD n := (diagE a).pull g
@[simp] theorem flat_one (a : n → ℝ) : flat 1 a = diagE a := pull_one _
theorem flat_zero (g : GL n ℝ) : flat g 0 = (1 : SPD n).pull g := by simp [flat]
theorem pull_flat (g h : GL n ℝ) (a : n → ℝ) :
    (flat g a).pull h = flat (g * h) a := pull_pull ..
theorem eval_flat (g : GL n ℝ) (a x : n → ℝ) :
    (flat g a).eval x = ∑ i, Real.exp (a i) * (g.val *ᵥ x) i ^ 2 := by
  rw [flat, eval_pull, eval_diagE]
theorem inv_flat (g : GL n ℝ) (a : n → ℝ) :
    (flat g a)⁻¹ = flat (star g⁻¹) (-a) := by rw [flat, flat, inv_pull, inv_diagE]
theorem flat_shift (g : GL n ℝ) (a b : n → ℝ) :
    flat ((diagE ((1/2 : ℝ) • a)).gl * g) b = flat g (a + b) := by
  rw [← pull_flat, flat, flat]
  congr 1
  apply gl_injective
  rw [gl_pull, star_gl, ← gl_diagE_add, ← gl_diagE_add, add_right_comm _ b, ← add_smul]
  norm_num
section Scale
omit [Fintype n] [DecidableEq n]
end Scale
end Conjectures.Goldbach.BsdClosurePlaceCompleteApproxAux.SPD
namespace Conjectures.Goldbach.BsdClosurePlaceCompleteApproxAux.SPD
open Matrix
variable {n : Type*} [Fintype n] [DecidableEq n]
theorem det_pos (p : SPD n) : 0 < p.mat.det := p.posDef.det_pos
theorem spectral (p : SPD n) :
    ∃ (g : GL n ℝ) (a : n → ℝ), (1 : SPD n) = flat g 0 ∧ p = flat g a := by
  let h := p.posDef.isHermitian
  let U : GL n ℝ := Unitary.toUnits h.eigenvectorUnitary
  let a := fun i => Real.log (h.eigenvalues i)
  refine ⟨star U, a, gl_injective ?_, gl_injective ?_⟩
  · rw [flat_zero, gl_pull, star_star, gl_one, mul_one]
    change 1 = U * U⁻¹
    rw [mul_inv_cancel]
  · have e : (fun i => Real.exp (a i)) = h.eigenvalues :=
      funext fun i => Real.exp_log (p.posDef.eigenvalues_pos i)
    rw [flat, gl_pull, star_star]
    apply Units.ext
    rw [Units.val_mul, Units.val_mul, val_gl, val_gl, mat_diagE, e]
    have hh := h.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hh
    exact hh
theorem exists_pull_one (p : SPD n) : ∃ g, p = (1 : SPD n).pull g := by
  obtain ⟨g,a,-,e⟩ := spectral p
  refine ⟨(diagE ((1/2 : ℝ) • a)).gl * g, ?_⟩
  rw [← flat_zero, flat_shift, add_zero, e]
theorem exists_flat_zero (p q : SPD n) :
    ∃ (g : GL n ℝ) (b : n → ℝ), p = flat g 0 ∧ q = flat g b := by
  obtain ⟨k, rfl⟩ := exists_pull_one p
  obtain ⟨g,b,e,h⟩ := spectral (q.pull k⁻¹)
  exact ⟨g*k, b, by rw [e, pull_flat], by rw [← pull_flat, ← h, inv_pull_cancel]⟩
theorem exists_flat (p q : SPD n) :
    ∃ (g : GL n ℝ) (a b : n → ℝ), p = flat g a ∧ q = flat g b := by
  obtain ⟨g,b,h⟩ := exists_flat_zero p q
  exact ⟨g,0,b,h⟩
def flatOp (g : GL n ℝ) (v : n → ℝ) : Matrix n n ℝ :=
  g⁻¹.val * diagonal v * g.val
theorem trace_flatOp (g : GL n ℝ) (v : n → ℝ) :
    (flatOp g v).trace = ∑ i, v i := by
  rw [flatOp, trace_mul_cycle, Units.mul_inv, one_mul, trace_diagonal]
theorem mul_flatOp (g : GL n ℝ) (v w : n → ℝ) :
    flatOp g v * flatOp g w = flatOp g (fun i => v i * w i) := by
  simp only [flatOp, Matrix.mul_assoc]
  rw [Units.mul_inv_cancel_left, ← Matrix.mul_assoc (diagonal v), diagonal_mul_diagonal]
def ratio (p q : SPD n) := p.mat⁻¹ * q.mat
theorem ratio_eq (p q : SPD n) : ratio p q = (p.gl⁻¹ * q.gl).val := by
  rw [ratio, Units.val_mul, GeneralLinearGroup.coe_inv, val_gl, val_gl]
theorem ratio_inj (p : SPD n) : Function.Injective (ratio p) := by
  intro x y h
  rw [ratio_eq, ratio_eq] at h
  exact gl_injective (mul_left_cancel (Units.ext h))
theorem ratio_flat (g : GL n ℝ) (a b : n → ℝ) :
    ratio (flat g a) (flat g b) = flatOp g (fun i => Real.exp (b i - a i)) := by
  rw [ratio_eq]
  have e :
      (flat g a).gl⁻¹ * (flat g b).gl = g⁻¹ * (diagE (b - a)).gl * g := by
    rw [show b-a = -a+b from by rw [sub_eq_add_neg, add_comm],
      gl_diagE_add, ← inv_diagE, gl_inv]
    simp [flat, gl_pull, mul_assoc]
  rw [e, Units.val_mul, Units.val_mul, val_gl, mat_diagE]; rfl
private theorem changeBasis_iff (g h : GL n ℝ) (v w : n → ℝ) :
    flatOp g v = flatOp h w ↔ ∀ i j, (g.val * h⁻¹.val) i j ≠ 0 → v i = w j := by
  let M := g.val * h⁻¹.val
  have e : flatOp g v = flatOp h w ↔ diagonal v * M = M * diagonal w := by
    unfold M flatOp
    constructor
    · intro e
      have e' := congr(g.val * $e * h⁻¹.val)
      simpa only [mul_assoc, Units.mul_inv_cancel_left, Units.mul_inv, mul_one] using e'
    · intro e
      have e' := congr(g⁻¹.val * $e * h.val)
      simpa only [mul_assoc, Units.inv_mul_cancel_left, Units.inv_mul, mul_one] using e'
  rw [e, ← Matrix.ext_iff]
  simp only [diagonal_mul, mul_diagonal]
  refine forall_congr' fun i => forall_congr' fun j => ?_
  change v i * M i j = M i j * w j ↔ (M i j ≠ 0 → _)
  by_cases z : M i j = 0
  · simp [z]
  · rw [mul_comm, mul_right_inj' z]
    simp [z]
private theorem flatOp_consistent {g h : GL n ℝ} {a b c d : n → ℝ}
    (hp : flat g a = flat h c) (hq : flat g b = flat h d) (f : ℝ → ℝ) :
    flatOp g (fun i => f (b i - a i)) = flatOp h (fun i => f (d i - c i)) := by
  have e := congr(ratio $hp $hq)
  rw [ratio_flat, ratio_flat, changeBasis_iff] at e
  rw [changeBasis_iff]
  exact fun i j z => congrArg f (Real.exp_injective (e i j z))
private theorem exists_relative (p q : SPD n) (f : ℝ → ℝ) :
    ∃ A : Matrix n n ℝ, ∀ g a b, p = flat g a → q = flat g b →
      A = flatOp g (fun i => f (b i - a i)) := by
  obtain ⟨g,a,b,rfl,rfl⟩ := exists_flat p q
  exact ⟨_, fun _ _ _ hp hq => flatOp_consistent hp hq f⟩
def relative (p q : SPD n) (f : ℝ → ℝ) : Matrix n n ℝ :=
  (exists_relative p q f).choose
theorem relative_flat (g : GL n ℝ) (a b : n → ℝ) (f : ℝ → ℝ) :
    (flat g a).relative (flat g b) f = flatOp g (fun i => f (b i - a i)) :=
  (exists_relative _ _ f).choose_spec g a b rfl rfl
def dsq (p q : SPD n) : ℝ := (p.relative q (· ^ 2)).trace
theorem dsq_flat (g : GL n ℝ) (a b : n → ℝ) :
    (flat g a).dsq (flat g b) = ∑ i, (b i - a i) ^ 2 := by
  rw [dsq, relative_flat, trace_flatOp]
private theorem chord_aux (g : GL n ℝ) (a b : n → ℝ) (t : ℝ) :
    (flat g a).ratio (flat g ((1-t) • a + t • b)) =
      (flat g a).relative (flat g b) (fun z => Real.exp (t*z)) := by
  rw [ratio_flat, relative_flat]
  congr 1
  ext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring_nf
private theorem exists_chord (p q : SPD n) (t : ℝ) :
    ∃ r : SPD n, p.ratio r = p.relative q (fun z => Real.exp (t * z)) := by
  obtain ⟨g,a,b,rfl,rfl⟩ := exists_flat p q
  exact ⟨_, chord_aux ..⟩
def chord (p q : SPD n) (t : ℝ) : SPD n := (exists_chord p q t).choose
theorem ratio_chord (p q : SPD n) (t : ℝ) :
    p.ratio (p.chord q t) = p.relative q (fun z => Real.exp (t * z)) :=
  (exists_chord p q t).choose_spec
theorem chord_flat (g : GL n ℝ) (a b : n → ℝ) (t : ℝ) :
    (flat g a).chord (flat g b) t = flat g ((1-t) • a + t • b) :=
  ratio_inj _ ((ratio_chord ..).trans (chord_aux ..).symm)
variable (p q : SPD n)
@[simp] theorem chord_zero : p.chord q 0 = p := by
  obtain ⟨g,a,b,rfl,rfl⟩ := exists_flat p q
  simp [chord_flat]
@[simp] theorem chord_one : p.chord q 1 = q := by
  obtain ⟨g,a,b,rfl,rfl⟩ := exists_flat p q
  simp [chord_flat]
@[simp] theorem chord_self (t : ℝ) : p.chord p t = p := by
  obtain ⟨g,rfl⟩ := exists_pull_one p
  rw [← flat_zero]
  simp [chord_flat]
@[simp] theorem dsq_self : p.dsq p = 0 := by
  obtain ⟨g,rfl⟩ := exists_pull_one p
  rw [← flat_zero]
  simp [dsq_flat]
theorem dsq_nonneg : 0 ≤ p.dsq q := by
  obtain ⟨g,a,b,rfl,rfl⟩ := exists_flat p q
  rw [dsq_flat]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
theorem dsq_comm : p.dsq q = q.dsq p := by
  obtain ⟨g,a,b,rfl,rfl⟩ := exists_flat p q
  rw [dsq_flat, dsq_flat]
  exact Finset.sum_congr rfl fun _ _ => by ring
@[simp] theorem dsq_eq_zero : p.dsq q = 0 ↔ p = q := by
  constructor
  · obtain ⟨g,a,b,rfl,rfl⟩ := exists_flat p q
    rw [dsq_flat, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)]
    simp
    intro h
    have : b = a := funext fun i => sub_eq_zero.mp (h i)
    rw [this]
  · rintro rfl; simp
theorem dsq_chord (s t : ℝ) :
    (p.chord q s).dsq (p.chord q t) = (t-s)^2 * p.dsq q := by
  obtain ⟨g,a,b,rfl,rfl⟩ := exists_flat p q
  rw [chord_flat, chord_flat, dsq_flat, dsq_flat, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ← mul_pow]
  congr 1
  ring
theorem dsq_pull (h : GL n ℝ) : (p.pull h).dsq (q.pull h) = p.dsq q := by
  obtain ⟨g,a,b,rfl,rfl⟩ := exists_flat p q
  simp only [pull_flat, dsq_flat]
theorem dsq_inv : p⁻¹.dsq q⁻¹ = p.dsq q := by
  obtain ⟨g,a,b,rfl,rfl⟩ := exists_flat p q
  simp [inv_flat, dsq_flat]
  exact Finset.sum_congr rfl fun _ _ => by ring
end Conjectures.Goldbach.BsdClosurePlaceCompleteApproxAux.SPD
namespace Conjectures.Goldbach.BsdClosurePlaceCompleteApproxAux.SPD
open Matrix Filter Topology
variable {n : Type*} [Fintype n] [DecidableEq n]
open scoped Matrix.Norms.Frobenius
open Real (exp)
variable (p q : SPD n)
instance : Dist (SPD n) := ⟨fun p q => √(p.dsq q)⟩
theorem dist_eq : dist p q = √(p.dsq q) := rfl
theorem dist_sq : dist p q ^ 2 = p.dsq q := Real.sq_sqrt (p.dsq_nonneg _)
theorem dist_pull (g : GL n ℝ) : dist (p.pull g) (q.pull g) = dist p q := by
  simp [dist_eq, dsq_pull]
theorem dist_inv : dist p⁻¹ q⁻¹ = dist p q := by simp [dist_eq, dsq_inv]
theorem dist_chord (s t : ℝ) :
    dist (p.chord q s) (p.chord q t) = |t-s| * dist p q := by
  rw [dist_eq, dist_eq, dsq_chord, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]
theorem dist_chord_right (t : ℝ) : dist p (p.chord q t) = |t| * dist p q := by
  simpa using p.dist_chord q 0 t
theorem coord_le_dist (g : GL n ℝ) (a b : n → ℝ) (i : n) :
    |b i - a i| ≤ dist (flat g a) (flat g b) := by
  rw [dist_eq, dsq_flat, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (Finset.single_le_sum
    (f := fun j => (b j - a j)^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i))
def defect : ℝ := ((q.mat⁻¹ - p.mat⁻¹) * (p.mat - q.mat)).trace
@[simp] theorem inv_mul_mat : p.mat⁻¹ * p.mat = 1 := by
  rw [← val_gl, ← GeneralLinearGroup.coe_inv, Units.inv_mul]
@[simp] theorem mat_mul_inv : p.mat * p.mat⁻¹ = 1 := by
  rw [← val_gl, ← GeneralLinearGroup.coe_inv, Units.mul_inv]
theorem defect_trace :
    p.defect q = (p.ratio q).trace + (q.ratio p).trace - 2 * Fintype.card n := by
  simp [defect, sub_mul, mul_sub, ratio]; ring
theorem defect_flat (g : GL n ℝ) (a b : n → ℝ) :
    (flat g a).defect (flat g b) =
      ∑ i, (exp (b i - a i) + exp (-(b i - a i)) - 2) := by
  simp [defect_trace, ratio_flat, trace_flatOp, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, mul_comm]
private theorem exp_bounds (x : ℝ) :
    x^2 ≤ exp x + exp (-x) - 2 ∧ exp x + exp (-x) - 2 ≤ exp |x| * x^2 := by
  wlog hx : 0 ≤ x
  · simpa [add_comm] using this (-x) (by linarith)
  constructor
  · have h := Real.self_le_sinh_iff.mpr (show 0 ≤ x/2 by positivity)
    rw [Real.sinh_eq] at h
    calc x^2
      _ ≤ (exp (x/2) - exp (-(x/2)))^2 := pow_le_pow_left₀ hx (by linarith) 2
      _ = _ := by rw [sub_sq, mul_assoc]; simp only [sq, ← Real.exp_add]; ring_nf; simp; ring
  · rw [abs_of_nonneg hx]
    calc
      _ = exp x * (1 - exp (-x))^2 := by
        rw [sub_sq, sq, sq]
        simp only [mul_add, mul_sub, mul_one]
        have e : exp x * exp (-x) = 1 := by rw [← Real.exp_add]; simp
        linear_combination (2 - exp (-x)) * e
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
        apply pow_le_pow_left₀
        · simp [hx]
        · linarith [Real.add_one_le_exp (-x)]
theorem dsq_le_defect : p.dsq q ≤ p.defect q := by
  obtain ⟨g,a,b,rfl,rfl⟩ := exists_flat p q
  rw [dsq_flat, defect_flat]
  exact Finset.sum_le_sum fun _ _ => (exp_bounds _).1
theorem defect_le : p.defect q ≤ exp (dist p q) * p.dsq q := by
  obtain ⟨g,a,b,rfl,rfl⟩ := exists_flat p q
  rw [defect_flat, dsq_flat, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => (exp_bounds _).2.trans
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (coord_le_dist g a b i)) (sq_nonneg _))
def specFn (f : ℝ → ℝ) : Matrix n n ℝ := (1 : SPD n).relative p f
theorem specFn_flat {g : GL n ℝ} (hg : 1 = flat g 0) (a : n → ℝ) (f : ℝ → ℝ) :
    (flat g a).specFn f = flatOp g (fun i => f (a i)) := by
  simp [specFn, hg, relative_flat]
theorem orth_of_flat {g : GL n ℝ} (hg : 1 = flat g 0) : g.valᵀ = g⁻¹.val := by
  have e := congr(gl $hg)
  rw [flat_zero, gl_pull, gl_one, mul_one] at e
  rw [← val_star, show star g = g⁻¹ from by rw [eq_inv_iff_mul_eq_one]; exact e.symm]
theorem transpose_specFn (f : ℝ → ℝ) : (p.specFn f)ᵀ = p.specFn f := by
  obtain ⟨g,a,h,rfl⟩ := spectral p
  simp [specFn_flat h, flatOp, ← orth_of_flat h, mul_assoc]
theorem specFn_exp : p.specFn exp = p.mat := by
  obtain ⟨g,a,h,rfl⟩ := spectral p
  rw [specFn_flat h, flatOp, flat, mat_pull, orth_of_flat h, mat_diagE]
theorem specFn_negExp :
    p.specFn (fun x => -exp (-x)) = -p.mat⁻¹ := by
  obtain ⟨g,a,h,rfl⟩ := spectral p
  have e := ratio_flat g a 0
  rw [← h, ratio, mat_one, mul_one] at e
  rw [specFn_flat h, e]
  simp only [Pi.zero_apply, zero_sub, flatOp]
  rw [← diagonal_neg, mul_neg, neg_mul]
private theorem trace_cross (A B : Matrix n n ℝ) (g h : GL n ℝ) :
    (A * B).trace =
      ((g.val * A * h⁻¹.val) * (h.val * B * g⁻¹.val)).trace := by
  simp only [mul_assoc, Units.inv_mul_cancel_left]
  rw [← mul_assoc A, ← mul_assoc, trace_mul_cycle _ _ g⁻¹.val, Units.inv_mul, one_mul]
private theorem cross_coord (g h : GL n ℝ) (v w : n → ℝ) (i j : n) :
    (g.val * (flatOp g v - flatOp h w) * h⁻¹.val) i j =
      (v i - w j) * (g.val * h⁻¹.val) i j := by
  simp only [flatOp, mul_sub, sub_mul, mul_assoc, Units.mul_inv_cancel_left, Units.mul_inv, mul_one]
  rw [← mul_assoc _ _ (diagonal w), Matrix.sub_apply, diagonal_mul, mul_diagonal]
  ring
theorem overlap {g h : GL n ℝ} (hg : 1 = flat g 0) (hh : 1 = flat h 0)
    (a b : n → ℝ) (f k : ℝ → ℝ) :
    (((flat g a).specFn f - (flat h b).specFn f) *
      ((flat g a).specFn k - (flat h b).specFn k)).trace =
    ∑ i, ∑ j, ((f (a i)-f (b j)) * (k (a i)-k (b j))) * (g.val * h⁻¹.val) i j ^ 2 := by
  let A := (flat g a).specFn k - (flat h b).specFn k
  have sym : Aᵀ = A := by simp [A, transpose_specFn]
  have e : h.val * A * g⁻¹.val = (g.val * A * h⁻¹.val)ᵀ := by
    rw [transpose_mul, transpose_mul, sym, ← orth_of_flat hh, transpose_transpose,
      orth_of_flat hg, mul_assoc]
  unfold A at e
  rw [trace_cross _ _ g h, e]
  simp only [specFn_flat hg, specFn_flat hh]
  unfold trace
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [diag_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [transpose_apply, cross_coord, cross_coord]
  ring
omit [DecidableEq n] in
theorem frob_sq {m : Type*} [Fintype m] (A : Matrix n m ℝ) :
    ‖A‖^2 = ∑ i, ∑ j, A i j ^ 2 := by
  rw [frobenius_norm_def]
  rw [← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity)]
  simp
omit [DecidableEq n] in
theorem frob_sq_trace {m : Type*} [Fintype m] (A : Matrix n m ℝ) :
    ‖A‖^2 = (A * Aᵀ).trace := by
  rw [frob_sq]
  simp [trace, Matrix.mul_apply, sq]
def logm : Matrix n n ℝ := p.specFn id
theorem norm_logm : ‖p.logm‖ = dist 1 p := by
  rw [dist_eq, ← Real.sqrt_sq (norm_nonneg _)]
  congr 1
  rw [logm, frob_sq_trace, transpose_specFn]
  obtain ⟨g,a,h,rfl⟩ := spectral p
  rw [specFn_flat h, mul_flatOp, trace_flatOp, h, dsq_flat]
  simp [sq]
private theorem scalar_step (x y : ℝ) :
    (x-y)*(x-y) ≤ (-exp (-x) - -exp (-y)) * (exp x - exp y) := by
  rw [← sq]
  apply (exp_bounds (x-y)).1.trans
  apply le_of_eq
  rw [mul_sub, sub_mul, sub_mul]
  simp only [neg_mul, ← Real.exp_add]; ring_nf; simp; ring
theorem logm_le_defect : ‖p.logm - q.logm‖^2 ≤ p.defect q := by
  have e : q.mat⁻¹ - p.mat⁻¹ = p.specFn (fun x => -exp (-x)) - q.specFn (fun x => -exp (-x)) := by
    rw [specFn_negExp, specFn_negExp]; abel
  rw [frob_sq_trace, transpose_sub, logm, logm, transpose_specFn, transpose_specFn,
    defect, e, ← specFn_exp, ← specFn_exp]
  obtain ⟨g,a,hg,rfl⟩ := spectral p
  obtain ⟨h,b,hh,rfl⟩ := spectral q
  rw [overlap hg hh, overlap hg hh]
  exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_right (scalar_step ..) (sq_nonneg _)
theorem sharpen_dist_bound {F : SPD n → SPD n → ℝ}
    (triangle : ∀ x y z, F x z ≤ F x y + F y z) (c : ℝ)
    (bound : ∀ x y, F x y ≤ exp (dist x y * c) * dist x y) :
    F p q ≤ dist p q := by
  have step : ∀ (n : ℕ) x y, F x y ≤ exp (dist x y * c / 2^n) * dist x y := by
    intro n
    induction n with
    | zero => simpa using bound
    | succ n ih =>
      intro x y
      let z := x.chord y (1/2)
      apply (triangle x z y).trans
      apply (add_le_add (ih x z) (ih z y)).trans
      have hx : dist x z = dist x y / 2 := by
        dsimp [z]
        rw [dist_chord_right, abs_of_pos (by norm_num)]; ring
      have hy : dist z y = dist x y / 2 := by
        have e := dist_chord x y (1/2) 1
        rw [chord_one, abs_of_pos (by norm_num)] at e
        exact e.trans (by ring)
      rw [hx, hy, pow_succ, show dist x y / 2 * c / 2^n = dist x y * c / (2^n*2) by ring]
      exact le_of_eq (by ring)
  have lim : Tendsto (fun k : ℕ => exp (dist p q * c / 2^k) * dist p q) atTop (𝓝 (dist p q)) := by
    have l : Tendsto (fun k : ℕ => dist p q * c / 2^k) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
    simpa using (Real.continuous_exp.tendsto 0 |>.comp l).mul_const (dist p q)
  exact ge_of_tendsto' lim (fun k => step k p q)
theorem norm_logm_sub_le : ‖p.logm - q.logm‖ ≤ dist p q := by
  refine sharpen_dist_bound p q (F := fun x y => ‖x.logm - y.logm‖)
    (fun _ _ _ => norm_sub_le_norm_sub_add_norm_sub ..) (1/2) ?_
  intro x y
  have d : 0 ≤ dist x y := Real.sqrt_nonneg _
  apply le_of_sq_le_sq _ (mul_nonneg (Real.exp_pos _).le d)
  rw [mul_pow, dist_sq, sq (exp _), ← Real.exp_add, show dist x y * (1/2) + _ = dist x y by ring]
  exact (x.logm_le_defect y).trans (x.defect_le y)
theorem triangle (r : SPD n) :
    dist p r ≤ dist p q + dist q r := by
  obtain ⟨g,rfl⟩ := exists_pull_one p
  rw [← dist_pull _ _ g⁻¹, ← dist_pull _ q g⁻¹, ← dist_pull q r g⁻¹, pull_inv_cancel,
    ← norm_logm, ← norm_logm]
  generalize q.pull g⁻¹ = x
  generalize r.pull g⁻¹ = y
  calc
    _ ≤ ‖x.logm‖ + ‖x.logm - y.logm‖ := by
      simpa using norm_sub_le x.logm (x.logm - y.logm)
    _ ≤ _ := by gcongr; exact norm_logm_sub_le ..
instance : MetricSpace (SPD n) where
  dist_self p := by simp [dist_eq]
  dist_comm p q := by rw [dist_eq, dist_eq, dsq_comm]
  dist_triangle := triangle
  eq_of_dist_eq_zero {p q} h := by rwa [dist_eq, Real.sqrt_eq_zero (dsq_nonneg ..), dsq_eq_zero] at h
end Conjectures.Goldbach.BsdClosurePlaceCompleteApproxAux.SPD
namespace Conjectures.Goldbach.BsdClosurePlaceCompleteApproxAux.SPD
open Matrix
variable {n : Type*} [Fintype n] [DecidableEq n]
variable {m : Type*} [Fintype m] [DecidableEq m]
section
variable {R : Type*} [Ring R]
def glBlock (g : GL n R) (h : GL m R) : GL (n ⊕ m) R where
  val := fromBlocks g.val 0 0 h.val
  inv := fromBlocks g⁻¹.val 0 0 h⁻¹.val
  val_inv := by simp [fromBlocks_multiply]
  inv_val := by simp [fromBlocks_multiply]
theorem val_glBlock (g : GL n R) (h : GL m R) :
    (glBlock g h).val = fromBlocks g.val 0 0 h.val := rfl
theorem inv_glBlock (g : GL n R) (h : GL m R) :
    (glBlock g h)⁻¹ = glBlock g⁻¹ h⁻¹ := Units.ext rfl
def upperGL (X : Matrix n m R) : GL (n ⊕ m) R where
  val := fromBlocks 1 X 0 1
  inv := fromBlocks 1 (-X) 0 1
  val_inv := by simp [fromBlocks_multiply]
  inv_val := by simp [fromBlocks_multiply]
theorem val_upperGL (X : Matrix n m R) :
    (upperGL X).val = fromBlocks 1 X 0 1 := rfl
theorem upperGL_add (X Y : Matrix n m R) :
    upperGL (X + Y) = upperGL X * upperGL Y :=
  Units.ext (by simp [val_upperGL, fromBlocks_multiply, add_comm])
@[simp] theorem upperGL_zero : upperGL (0 : Matrix n m R) = 1 :=
  Units.ext (by simp [val_upperGL])
theorem inv_upperGL (X : Matrix n m R) : (upperGL X)⁻¹ = upperGL (-X) := Units.ext rfl
theorem upperGL_glBlock (X : Matrix n m R) (g : GL n R) (h : GL m R) :
    upperGL X * glBlock g h = glBlock g h * upperGL (g⁻¹.val * X * h.val) := by
  apply Units.ext
  simp [val_upperGL, val_glBlock, fromBlocks_multiply, ← Matrix.mul_assoc]
def lowerGL (X : Matrix m n R) : GL (n ⊕ m) R where
  val := fromBlocks 1 0 X 1
  inv := fromBlocks 1 0 (-X) 1
  val_inv := by simp [fromBlocks_multiply]
  inv_val := by simp [fromBlocks_multiply]
theorem val_lowerGL (X : Matrix m n R) :
    (lowerGL X).val = fromBlocks 1 0 X 1 := rfl
def glReindex (e : n ≃ m) : GL n R ≃* GL m R :=
  Units.mapEquiv (reindexRingEquiv R e).toMulEquiv
theorem val_glReindex (e : n ≃ m) (g : GL n R) :
    (glReindex e g).val = g.val.submatrix e.symm e.symm := rfl
end
section
omit [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
def restrict (p : SPD n) (e : m ↪ n) : SPD m :=
  ⟨p.mat.submatrix e e, p.posDef.submatrix e.injective⟩
theorem mat_restrict (p : SPD n) (e : m ↪ n) :
    (p.restrict e).mat = p.mat.submatrix e e := rfl
def relabel (p : SPD n) (e : n ≃ m) : SPD m := p.restrict e.symm.toEmbedding
theorem mat_relabel (p : SPD n) (e : n ≃ m) :
    (p.relabel e).mat = p.mat.submatrix e.symm e.symm := rfl
@[simp] theorem relabel_symm (p : SPD n) (e : n ≃ m) : (p.relabel e).relabel e.symm = p := by
  apply SPD.ext; ext i j; simp [mat_relabel]
end
section
variable (p q : SPD n) (e : n ≃ m)
omit [DecidableEq n] [DecidableEq m] in
theorem eval_relabel (x : m → ℝ) : (p.relabel e).eval x = p.eval (x ∘ e) := by
  rw [eval, eval, mat_relabel, submatrix_mulVec_equiv, e.symm_symm]
  unfold dotProduct
  rw [← e.sum_comp]
  simp
theorem relabel_pull (g : GL n ℝ) :
    (p.pull g).relabel e = (p.relabel e).pull (glReindex e g) := by
  apply ext_eval
  intro x
  rw [eval_relabel, eval_pull, eval_pull, eval_relabel, val_glReindex, submatrix_mulVec_equiv]
  simp [Function.comp_def]
theorem gl_relabel : (p.relabel e).gl = glReindex e p.gl := Units.ext rfl
theorem inv_relabel : (p.relabel e)⁻¹ = p⁻¹.relabel e :=
  gl_injective (by simp [gl_relabel])
end
variable (p : SPD n) (q : SPD m)
def block : SPD (n ⊕ m) := by
  refine ⟨fromBlocks p.mat 0 0 q.mat, ?_⟩
  obtain ⟨g,rfl⟩ := exists_pull_one p
  obtain ⟨h,rfl⟩ := exists_pull_one q
  simpa [mat_pull, val_glBlock, fromBlocks_transpose, fromBlocks_multiply] using
    ((1 : SPD (n ⊕ m)).pull (glBlock g h)).posDef
theorem mat_block : (p.block q).mat = fromBlocks p.mat 0 0 q.mat := rfl
theorem gl_block : (p.block q).gl = glBlock p.gl q.gl := Units.ext rfl
theorem inv_block : (p.block q)⁻¹ = p⁻¹.block q⁻¹ :=
  gl_injective (by simp [gl_block, inv_glBlock])
@[simp] theorem block_one : (1 : SPD n).block (1 : SPD m) = 1 :=
  SPD.ext (by simp [mat_block])
theorem eval_block (x : n → ℝ) (y : m → ℝ) :
    (p.block q).eval (Sum.elim x y) = p.eval x + q.eval y := by
  simp [eval, mat_block, fromBlocks_mulVec, dotProduct, Function.comp_def]
theorem pull_block (g : GL n ℝ) (h : GL m ℝ) :
    (p.block q).pull (glBlock g h) = (p.pull g).block (q.pull h) :=
  SPD.ext (by simp [mat_block, mat_pull, val_glBlock, fromBlocks_transpose, fromBlocks_multiply])
variable (E : SPD (n ⊕ m))
section
omit [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
def first : SPD n := E.restrict .inl
def second : SPD m := E.restrict .inr
theorem mat_blocks :
    fromBlocks E.first.mat E.mat.toBlocks₁₂ E.mat.toBlocks₁₂ᵀ E.second.mat = E.mat := by
  have e : E.mat.toBlocks₁₂ᵀ = E.mat.toBlocks₂₁ :=
    Matrix.ext fun _ _ => E.symm ..
  rw [e]
  exact E.mat.fromBlocks_toBlocks
end
omit [DecidableEq n] [DecidableEq m] in
theorem eval_first (x : n → ℝ) : E.first.eval x = E.eval (Sum.elim x 0) := by
  simp [eval, dotProduct, mulVec, first, mat_restrict]
omit [DecidableEq n] [DecidableEq m] in
theorem eval_second (y : m → ℝ) : E.second.eval y = E.eval (Sum.elim 0 y) := by
  simp [eval, dotProduct, mulVec, second, mat_restrict]
variable (C : Matrix n m ℝ)
def upper : SPD (n ⊕ m) := (p.block q).pull (upperGL C)
theorem eval_upper (x : n → ℝ) (y : m → ℝ) :
    (p.upper q C).eval (Sum.elim x y) = p.eval (x + C *ᵥ y) + q.eval y := by
  simp [upper, eval_pull, val_upperGL, fromBlocks_mulVec, eval_block, Function.comp_def]
theorem eval_upper_inv (x : n → ℝ) (y : m → ℝ) :
    (p.upper q C)⁻¹.eval (Sum.elim x y) = p⁻¹.eval x + q⁻¹.eval (y - Cᵀ *ᵥ x) := by
  rw [upper, inv_pull, inv_block, eval_pull, val_star, inv_upperGL, val_upperGL]
  simp [fromBlocks_transpose, fromBlocks_mulVec, Function.comp_def, eval_block,
    neg_mulVec, sub_eq_add_neg, add_comm]
@[simp] theorem first_upper : (p.upper q C).first = p :=
  ext_eval fun x => by simp [eval_first, eval_upper]
@[simp] theorem second_upper_inv : (p.upper q C)⁻¹.second = q⁻¹ :=
  ext_eval fun y => by simp [eval_second, eval_upper_inv]
theorem pull_upper_upper (D : Matrix n m ℝ) :
    (p.upper q C).pull (upperGL D) = p.upper q (C+D) := by
  rw [upper, upper, pull_pull, upperGL_add]
theorem pull_upper_block (g : GL n ℝ) (h : GL m ℝ) :
    (p.upper q C).pull (glBlock g h) =
      (p.pull g).upper (q.pull h) (g⁻¹.val * C * h.val) := by
  rw [upper, upper, pull_pull, upperGL_glBlock, ← pull_pull, pull_block]
theorem exists_upper : ∃ p q C, E = upper p q C := by
  let C := E.first.gl⁻¹.val * E.mat.toBlocks₁₂
  have e : E.first.mat * C = E.mat.toBlocks₁₂ := by
    unfold C
    rw [← val_gl, ← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul]
  let F := E.pull (upperGL C)⁻¹
  have off : F.mat.toBlocks₁₂ = 0 := by
    unfold F
    rw [mat_pull, inv_upperGL, val_upperGL]
    conv_lhs => arg 1; lhs; rhs; rw [← E.mat_blocks]
    simp [fromBlocks_transpose, fromBlocks_multiply, e]
  have block_eq : F.first.block F.second = F := by
    apply SPD.ext
    simpa [off, mat_block] using F.mat_blocks
  exact ⟨F.first, F.second, C, by rw [upper, block_eq, inv_pull_cancel]⟩
end Conjectures.Goldbach.BsdClosurePlaceCompleteApproxAux.SPD
namespace Conjectures.Goldbach.BsdClosurePlaceCompleteApproxAux.SPD
open Matrix Filter Topology
variable {n : Type*} [Fintype n] [DecidableEq n]
open Real (exp)
variable (p q : SPD n)
theorem eval_le : ∀ x, q.eval x ≤ exp (dist p q) * p.eval x := by
  intro x
  obtain ⟨g,a,b,rfl,rfl⟩ := exists_flat p q
  rw [eval_flat, eval_flat, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← mul_assoc, ← Real.exp_add]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr <|
    sub_le_iff_le_add.mp ((le_abs_self _).trans (coord_le_dist g a b i))) (sq_nonneg _)
theorem eval_ge (x : n → ℝ) : exp (-dist p q) * p.eval x ≤ q.eval x := by
  rw [dist_comm, Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)]
  exact eval_le ..
theorem continuous_eval_const (x : n → ℝ) : Continuous fun p : SPD n => p.eval x := by
  apply continuous_iff_continuousAt.mpr
  intro p
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le ?_ ?_
    (fun q => p.eval_ge q x) (fun q => p.eval_le q x)
  · simpa using (show Continuous fun q => exp (-dist p q) * p.eval x by fun_prop).tendsto p
  · simpa using (show Continuous fun q => exp (dist p q) * p.eval x by fun_prop).tendsto p
theorem entry_eq_eval (i j : n) :
    p.mat i j = (p.eval (Pi.single i 1 + Pi.single j 1)
      - p.eval (Pi.single i 1) - p.eval (Pi.single j 1)) / 2 := by
  simp [eval_add]; ring
theorem continuous_mat : Continuous (mat (n := n)) :=
  continuous_matrix fun i j => by
    simp_rw [entry_eq_eval]
    exact (((continuous_eval_const _).sub (continuous_eval_const _)).sub
      (continuous_eval_const _)).div_const _
variable {p q}
theorem tendsto_of_dsq {α : Type*} {l : Filter α} {f : α → SPD n}
    (h : Tendsto (fun i => (f i).dsq p) l (𝓝 0)) : Tendsto f l (𝓝 p) := by
  rw [tendsto_iff_dist_tendsto_zero]
  simpa [dist_eq] using h.sqrt
theorem tendsto_mat_iff {α : Type*} {l : Filter α} {f : α → SPD n} :
    Tendsto (fun i => (f i).mat) l (𝓝 p.mat) ↔ Tendsto f l (𝓝 p) := by
  refine ⟨fun h => ?_, fun h => (continuous_mat.tendsto p).comp h⟩
  apply tendsto_of_dsq
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
    (fun i => (f i).dsq_nonneg p) (fun i => (f i).dsq_le_defect p)
  have hi : ContinuousAt (fun A : Matrix n n ℝ => A⁻¹) p.mat := by
    apply continuousAt_matrix_inv
    rw [show (Ring.inverse : ℝ → ℝ) = Inv.inv from funext Ring.inverse_eq_inv]
    exact continuousAt_inv₀ p.det_pos.ne'
  have H : ContinuousAt
      (fun A => ((p.mat⁻¹ - A⁻¹) * (A - p.mat)).trace) p.mat := by fun_prop
  simpa [defect, Function.comp_def] using H.tendsto.comp h
variable {α : Type*} [TopologicalSpace α]
theorem continuous_mat_iff {f : α → SPD n} :
    Continuous (fun i => (f i).mat) ↔ Continuous f := by
  simp only [continuous_iff_continuousAt, ContinuousAt, tendsto_mat_iff]
instance : ContinuousInv (SPD n) where
  continuous_inv :=
    (show LipschitzWith 1 (fun p : SPD n => p⁻¹) from
      LipschitzWith.of_dist_le_mul fun p q => by simp [dist_inv]).continuous
theorem continuous_pull {f : α → SPD n} {g : α → GL n ℝ} (hf : Continuous f) (hg : Continuous g) :
    Continuous fun i => (f i).pull (g i) := by
  rw [← continuous_mat_iff]; simp only [mat_pull]
  have hfm : Continuous fun i => (f i).mat := continuous_mat.comp hf
  fun_prop
theorem continuous_diagE : Continuous (diagE (n := n)) := by
  rw [← continuous_mat_iff]; simp only [mat_diagE]; fun_prop
theorem continuous_flat {g : α → GL n ℝ} {a : α → n → ℝ}
    (hg : Continuous g) (ha : Continuous a) :
    Continuous fun i => flat (g i) (a i) := continuous_pull (continuous_diagE.comp ha) hg
open scoped Matrix.Norms.Frobenius
theorem compact_frame_box (R : ℝ) :
    IsCompact {g : GL n ℝ | ‖g.val‖ ≤ R ∧ ‖g⁻¹.val‖ ≤ R} := by
  let S := {A : Matrix n n ℝ | ‖A‖ ≤ R}
  have h : IsCompact S := by
    simpa [Metric.closedBall, S] using! isCompact_closedBall (0 : Matrix n n ℝ) R
  have h' : IsCompact (MulOpposite.unop ⁻¹' S) :=
    MulOpposite.opHomeomorph.symm.isCompact_preimage.mpr h
  exact Units.isClosedEmbedding_embedProduct.isCompact_preimage (h.prod h')
theorem norm_of_orth {g : GL n ℝ} (h : g.valᵀ = g⁻¹.val) :
    ‖g.val‖ = √(Fintype.card n) := by
  rw [← Real.sqrt_sq (norm_nonneg _), frob_sq_trace, h, Units.mul_inv, trace_one]
theorem compact_closedBall_one (R : ℝ) :
    IsCompact (Metric.closedBall (1 : SPD n) R) := by
  have H := ((compact_frame_box (n := n) (√(Fintype.card n))).prod
    (isCompact_Icc (a := fun _ : n => -R) (b := fun _ => R))).image
    (continuous_flat continuous_fst continuous_snd)
  refine H.of_isClosed_subset Metric.isClosed_closedBall ?_
  intro p hp
  rw [Metric.mem_closedBall, dist_comm] at hp
  obtain ⟨g,a,hg,rfl⟩ := spectral p
  refine ⟨(g,a), ⟨?_, ?_⟩, rfl⟩
  · have e := orth_of_flat hg
    exact ⟨(norm_of_orth e).le, by rw [← e, frobenius_norm_transpose]; exact (norm_of_orth e).le⟩
  · have h (i) : |a i| ≤ R := by
      apply le_trans _ hp
      simpa [← hg] using coord_le_dist g 0 a i
    exact ⟨fun i => (abs_le.mp (h i)).1, fun i => (abs_le.mp (h i)).2⟩
instance : ProperSpace (SPD n) :=
  ProperSpace.of_seq_closedBall tendsto_id (Eventually.of_forall compact_closedBall_one)
end Conjectures.Goldbach.BsdClosurePlaceCompleteApproxAux.SPD
namespace Conjectures.Goldbach.BsdClosurePlaceCompleteApproxAux.Frames
open SPD Matrix
variable {m n : Type*}
def zv (x : n → ℤ) : n → ℝ := fun i => (x i : ℝ)
@[simp] theorem zv_apply (x : n → ℤ) (i : n) : zv x i = (x i : ℝ) := rfl
@[simp] theorem zv_zero : zv (0 : n → ℤ) = 0 := by ext; simp
@[simp] theorem zv_add (x y : n → ℤ) : zv (x+y) = zv x + zv y := by ext; simp
@[simp] theorem zv_sub (x y : n → ℤ) : zv (x-y) = zv x - zv y := by ext; simp
@[simp] theorem zv_neg (x : n → ℤ) : zv (-x) = -zv x := by ext; simp
@[simp] theorem zv_zsmul (a : ℤ) (x : n → ℤ) :
    zv (a • x) = (a : ℝ) • zv x := by ext; simp
@[simp] theorem zv_nsmul (a : ℕ) (x : n → ℤ) :
    zv (a • x) = (a : ℝ) • zv x := by ext; simp
theorem zv_injective : Function.Injective (zv (n := n)) := by
  intro x y h
  ext i
  simpa using congrFun h i
@[simp] theorem zv_eq_zero (x : n → ℤ) : zv x = 0 ↔ x = 0 :=
  by rw [← zv_zero, zv_injective.eq_iff]
theorem dot_zv [Fintype n] (x y : n → ℤ) : zv x ⬝ᵥ zv y = ((x ⬝ᵥ y : ℤ) : ℝ) := by
  simp [dotProduct]
@[simp] theorem zv_elim (x : n → ℤ) (y : m → ℤ) :
    zv (Sum.elim x y) = Sum.elim (zv x) (zv y) := by ext (_|_) <;> rfl
def zm (A : Matrix n m ℤ) : Matrix n m ℝ := A.map (Int.castRingHom ℝ)
@[simp] theorem zm_apply (A : Matrix n m ℤ) (i : n) (j : m) :
    zm A i j = (A i j : ℝ) := rfl
theorem zm_vecMulVec (x : n → ℤ) (y : m → ℤ) :
    zm (vecMulVec x y) = vecMulVec (zv x) (zv y) := by
  ext; simp [vecMulVec]
theorem zv_mulVec [Fintype m] (A : Matrix n m ℤ) (x : m → ℤ) :
    zv (A *ᵥ x) = zm A *ᵥ zv x := by
  ext; simp [mulVec, dotProduct]
variable [Fintype n] [DecidableEq n]
def zg : GL n ℤ →* GL n ℝ :=
  GeneralLinearGroup.map (Int.castRingHom ℝ)
theorem val_zg (g : GL n ℤ) : (zg g).val = zm g.val := rfl
theorem zg_star (g : GL n ℤ) : zg (star g) = star (zg g) := by
  apply Units.ext
  rw [val_star, val_zg, val_zg, Units.coe_star, star_eq_conjTranspose,
    conjTranspose_eq_transpose_of_trivial]
  rfl
variable [Fintype m] [DecidableEq m]
theorem zg_glReindex (e : n ≃ m) (g : GL n ℤ) :
    zg (glReindex e g) = glReindex e (zg g) := Units.ext rfl
theorem zg_glBlock (g : GL n ℤ) (h : GL m ℤ) :
    zg (glBlock g h) = glBlock (zg g) (zg h) := by
  apply Units.ext
  simp [val_zg, val_glBlock, zm, fromBlocks_map]
theorem zg_upperGL (C : Matrix n m ℤ) : zg (upperGL C) = upperGL (zm C) := by
  apply Units.ext
  simp [val_zg, val_upperGL, zm, fromBlocks_map]
theorem zg_lowerGL (C : Matrix m n ℤ) : zg (lowerGL C) = lowerGL (zm C) := by
  apply Units.ext
  simp [val_zg, val_lowerGL, zm, fromBlocks_map]
open Topology
omit [Fintype n] [DecidableEq n] in
theorem closedEmbedding_zv : IsClosedEmbedding (zv (n := n)) :=
  IsClosedEmbedding.piMap (fun _ => Int.isClosedEmbedding_coe_real)
end Conjectures.Goldbach.BsdClosurePlaceCompleteApproxAux.Frames
namespace Conjectures.Goldbach.BsdClosurePlaceCompleteApproxAux.Frames
open SPD Matrix
variable {n : Type*} [Fintype n]
def Prim (x : n → ℤ) : Prop := ∃ u : n → ℤ, x ⬝ᵥ u = 1
theorem Prim.ne_zero {x : n → ℤ} (h : Prim x) : x ≠ 0 := by
  rintro rfl
  obtain ⟨u,h⟩ := h; simp at h
theorem exists_prim {x : n → ℤ} (hx : x ≠ 0) :
    ∃ (y : n → ℤ) (d : ℤ), Prim y ∧ 0 < d ∧ x = d • y := by
  classical
  have pos : 0 < x ⬝ᵥ x := lt_of_le_of_ne
    (Finset.sum_nonneg fun i _ => mul_self_nonneg (x i))
    (Ne.symm (dotProduct_self_eq_zero.not.mpr hx))
  obtain ⟨d,⟨hd,u,hu⟩,least⟩ := Int.exists_least_of_bdd
    (P := fun d => 0 < d ∧ ∃ u, x ⬝ᵥ u = d)
    ⟨0,fun _ h => h.1.le⟩
    ⟨_,pos,x,rfl⟩
  let y := fun i => x i / d
  have e : x = d • y := by
    ext i
    have mod : x i % d ≤ 0 := by
      by_contra! h
      apply (Int.emod_lt_of_pos _ hd).not_ge
      refine least _ ⟨h, Pi.single i 1 - (y i) • u, ?_⟩
      rw [dotProduct_sub, dotProduct_smul, hu, dotProduct_single, Int.emod_def,
        smul_eq_mul, mul_comm _ d, mul_one]
    have r := le_antisymm mod (Int.emod_nonneg _ hd.ne')
    exact (Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero r)).symm
  refine ⟨y,d,⟨u,?_⟩,hd,e⟩
  rw [e, smul_dotProduct, smul_eq_mul] at hu
  exact mul_left_cancel₀ hd.ne' (hu.trans (mul_one d).symm)
theorem sup_le_sqrt_dot (x : n → ℝ) : ‖x‖ ≤ √(x ⬝ᵥ x) := by
  rw [pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
  intro i
  rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs, sq]
  exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun i => x i * x i)
    (fun _ _ => mul_self_nonneg _) (Finset.mem_univ i))
theorem sup_sq_le_dot (x : n → ℝ) : ‖x‖^2 ≤ x ⬝ᵥ x := by
  have h : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  rw [← Real.sq_sqrt h]
  exact pow_le_pow_left₀ (norm_nonneg _) (sup_le_sqrt_dot x) _
theorem finite_z_sublevel (p : SPD n) (B : ℝ) :
    {x : n → ℤ | p.eval (zv x) ≤ B}.Finite := by
  classical
  have k := isCompact_closedBall (0 : n → ℝ) (√(Real.exp (dist p 1) * B))
  apply (closedEmbedding_zv.isCompact_preimage k).finite_of_discrete.subset
  intro x hx
  rw [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right]
  apply (sup_le_sqrt_dot _).trans
  rw [← eval_one]
  exact Real.sqrt_le_sqrt ((p.eval_le 1 _).trans
    (mul_le_mul_of_nonneg_left hx (Real.exp_pos _).le))
def minSq (p : SPD n) : ℝ := ⨅ x : {x : n → ℤ // x ≠ 0}, p.eval (zv x.1)
theorem minSq_le (p : SPD n) {x : n → ℤ} (hx : x ≠ 0) : minSq p ≤ p.eval (zv x) :=
  ciInf_le (f := fun x : {x : n → ℤ // x ≠ 0} => p.eval (zv x.1))
    ⟨0, Set.forall_mem_range.mpr (fun _ => p.eval_nonneg _)⟩ ⟨x,hx⟩
variable [Nonempty n]
theorem le_minSq (p : SPD n) {b : ℝ} (h : ∀ x, x ≠ 0 → b ≤ p.eval (zv x)) :
    b ≤ minSq p := by
  have : Nonempty {x : n → ℤ // x ≠ 0} := ⟨⟨1,one_ne_zero⟩⟩
  exact le_ciInf fun x => h x x.property
theorem exists_prim_min (p : SPD n) : ∃ x, Prim x ∧ p.eval (zv x) = minSq p := by
  let s := {x | p.eval (zv x) ≤ p.eval (zv 1)} ∩ {x | x ≠ 0}
  obtain ⟨v,⟨hv,hv0⟩,h⟩ := Set.exists_min_image s (fun x => p.eval (zv x))
    ((finite_z_sublevel p _).inter_of_left _) ⟨1, by simp, by simp⟩
  have b : p.eval (zv v) ≤ minSq p := by
    apply le_minSq
    intro x hx
    rcases le_total (p.eval (zv x)) (p.eval (zv 1)) with le|le
    · exact h x ⟨le,hx⟩
    · exact le_trans hv le
  obtain ⟨x,d,hx,hd,rfl⟩ := exists_prim hv0
  refine ⟨x,hx, le_antisymm (le_trans ?_ b) (minSq_le p hx.ne_zero)⟩
  rw [zv_zsmul, eval_smul]
  exact le_mul_of_one_le_left (p.eval_nonneg _) (one_le_pow₀ (by exact_mod_cast hd))
theorem minSq_pos (p : SPD n) : 0 < minSq p := by
  obtain ⟨x,hx,e⟩ := exists_prim_min p
  exact e ▸ p.eval_pos ((zv_eq_zero _).not.mpr hx.ne_zero)
variable [DecidableEq n]
private theorem minSq_le_pull (p : SPD n) (g : GL n ℤ) :
    minSq p ≤ minSq (p.pull (zg g)) := by
  apply le_minSq
  intro x hx
  rw [eval_pull, val_zg, ← zv_mulVec]
  apply minSq_le
  intro e
  apply hx
  have h := congr(g⁻¹.val *ᵥ $e)
  rwa [mulVec_mulVec, Units.inv_mul, one_mulVec, mulVec_zero] at h
@[simp] theorem minSq_pull_zg (p : SPD n) (g : GL n ℤ) :
    minSq (p.pull (zg g)) = minSq p := by
  refine le_antisymm ?_ (minSq_le_pull p g)
  simpa using minSq_le_pull (p.pull (zg g)) g⁻¹
@[simp] theorem minSq_inv_pull_zg (p : SPD n) (g : GL n ℤ) :
    minSq ((p.pull (zg g))⁻¹) = minSq (p⁻¹) := by
  rw [inv_pull, ← map_inv, ← zg_star, minSq_pull_zg]
section
omit [DecidableEq n]
variable {m : Type*} [Fintype m] [Nonempty m]
omit [Nonempty n] in
private theorem minSq_le_relabel (p : SPD n) (e : n ≃ m) :
    minSq p ≤ minSq (p.relabel e) := by
  apply le_minSq
  intro x hx
  rw [eval_relabel]
  refine minSq_le p (x := x ∘ e) ?_
  exact fun h => hx (funext fun j => by simpa using congrFun h (e.symm j))
theorem minSq_relabel (p : SPD n) (e : n ≃ m) :
    minSq (p.relabel e) = minSq p := by
  refine le_antisymm ?_ (minSq_le_relabel p e)
  simpa using minSq_le_relabel (p.relabel e) e.symm
omit [Nonempty m] in
theorem minSq_le_first (E : SPD (n ⊕ m)) : minSq E ≤ minSq E.first := by
  apply le_minSq
  intro x hx
  have e : Sum.elim (zv x) (0 : m → ℝ) = zv (Sum.elim x 0) := by simp
  rw [eval_first, e]
  exact minSq_le E (fun h => hx (funext fun i => congrFun h (.inl i)))
omit [Nonempty n] in
theorem minSq_le_second (E : SPD (n ⊕ m)) : minSq E ≤ minSq E.second := by
  apply le_minSq
  intro x hx
  have e : Sum.elim (0 : n → ℝ) (zv x) = zv (Sum.elim 0 x) := by simp
  rw [eval_second, e]
  exact minSq_le E (fun h => hx (funext fun i => congrFun h (.inr i)))
end
end Conjectures.Goldbach.BsdClosurePlaceCompleteApproxAux.Frames
namespace Conjectures.Goldbach.BsdClosurePlaceCompleteApproxAux.Frames
open SPD Matrix MeasureTheory
variable {n : Type*} [Fintype n] [DecidableEq n]
omit [DecidableEq n] in
def cube (a b : ℝ) : Set (n → ℝ) := Set.univ.pi fun _ => Set.Ico a b
section
omit [DecidableEq n]
omit [Fintype n] in
theorem mem_cube {a b : ℝ} {x : n → ℝ} :
    x ∈ cube a b ↔ ∀ i, a ≤ x i ∧ x i < b := by simp [cube, Set.mem_pi]
theorem measurable_cube (a b : ℝ) : MeasurableSet (cube (n := n) a b) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Ico
theorem volume_cube (a b : ℝ) :
    volume (cube (n := n) a b) = ENNReal.ofReal (b-a) ^ Fintype.card n := by
  simpa [cube] using (Real.volume_pi_Ico (a := fun _ : n => a) (b := fun _ => b))
omit [Fintype n] in
theorem mem_unit (x : n → ℝ) (z : n → ℤ) :
    x - zv z ∈ cube 0 1 ↔ (fun i => ⌊x i⌋) = z := by
  simp [mem_cube, funext_iff, Int.floor_eq_iff, sub_lt_iff_lt_add', sub_nonneg]
omit [Fintype n] in
theorem pack_unit_cover (x : n → ℝ) : ∃ z, x - zv z ∈ cube 0 1 :=
  ⟨_, (mem_unit ..).mpr rfl⟩
theorem volume_le_of_pack {S : Set (n → ℝ)} (hS : MeasurableSet S)
    (h : ∀ x ∈ S, ∀ y ∈ S, ∀ z, x - y = zv z → z = 0) :
    volume S ≤ 1 := by
  let f (z : n → ℤ) := {x | x ∈ S ∧ x - zv z ∈ cube 0 1}
  let g z := (· + zv z) ⁻¹' f z
  have cover : S ⊆ ⋃ z, f z := by
    intro x hx
    obtain ⟨z,hz⟩ := pack_unit_cover x
    exact Set.mem_iUnion.mpr ⟨z, hx,hz⟩
  have disj : Pairwise (Function.onFun Disjoint g) := by
    intro z w ne
    apply Set.disjoint_left.mpr
    intro x hz hw
    have e := h (x + zv z) hz.1 (x + zv w) hw.1 (z-w) (by simp)
    exact ne (sub_eq_zero.mp e)
  have meas (z) : MeasurableSet (g z) :=
    (hS.inter ((measurable_cube ..).preimage (measurable_id.sub_const _))).preimage
      (measurable_id.add_const _)
  calc
    _ ≤ ∑' z, volume (f z) := (measure_mono cover).trans (measure_iUnion_le _)
    _ = ∑' z, volume (g z) := tsum_congr fun z => (measure_preimage_add_right ..).symm
    _ = volume (⋃ z, g z) := (measure_iUnion disj meas).symm
    _ ≤ volume (cube (n := n) 0 1) := measure_mono (Set.iUnion_subset fun z x hx => by
      have h' : (x + zv z) - zv z ∈ cube 0 1 := hx.2
      simpa using h')
    _ = 1 := by simp [volume_cube]
end
def box (g : GL n ℝ) (a b : ℝ) := (g.val *ᵥ ·) ⁻¹' cube a b
theorem measurable_box (g : GL n ℝ) (a b : ℝ) : MeasurableSet (box g a b) :=
  (measurable_cube ..).preimage (by fun_prop)
theorem volume_box (g : GL n ℝ) {a b : ℝ} (h : a ≤ b) :
    volume (box g a b) = ENNReal.ofReal ((b-a)^Fintype.card n / |g.val.det|) := by
  change volume ((toLin' g.val) ⁻¹' cube a b) = _
  rw [← Measure.map_apply _ (measurable_cube ..),
    Real.map_matrix_volume_pi_eq_smul_volume_pi (GeneralLinearGroup.det_ne_zero g),
    smul_apply, volume_cube, smul_eq_mul, div_eq_mul_inv,
    ENNReal.ofReal_mul (pow_nonneg (sub_nonneg.mpr h) _), ENNReal.ofReal_pow (sub_nonneg.mpr h),
    abs_inv, mul_comm]
  fun_prop
def gram (g : GL n ℝ) : SPD n := (1 : SPD n).pull g
theorem eval_gram (g : GL n ℝ) (x : n → ℝ) :
    (gram g).eval x = (g.val *ᵥ x) ⬝ᵥ (g.val *ᵥ x) := by simp [gram, eval_pull]
theorem mat_gram (g : GL n ℝ) : (gram g).mat = g.valᵀ * g.val := by simp [gram, mat_pull]
theorem det_gram (g : GL n ℝ) : (gram g).mat.det = g.val.det^2 := by
  simp [mat_gram, det_mul, sq]
theorem pull_gram (g k : GL n ℝ) : (gram g).pull k = gram (g*k) := pull_pull ..
theorem inv_gram (g : GL n ℝ) : (gram g)⁻¹ = gram (star g⁻¹) := by
  rw [gram, inv_pull, gram, show (1 : SPD n)⁻¹ = 1 from gl_injective (by simp)]
theorem minkowski [Nonempty n] (p : SPD n) :
    (minSq p / Fintype.card n) ^ Fintype.card n ≤ p.mat.det := by
  obtain ⟨g,(rfl : p = gram g)⟩ := exists_pull_one p
  let c : ℝ := Fintype.card n
  have cp : 0 < c := Nat.cast_pos.mpr Fintype.card_pos
  let t := √(minSq (gram g) / c)
  have tp : 0 < t := Real.sqrt_pos.2 (div_pos (minSq_pos _) cp)
  have e : t^2 = minSq (gram g) / c := Real.sq_sqrt (div_pos (minSq_pos _) cp).le
  have v : volume (box g 0 t) ≤ 1 := by
    apply volume_le_of_pack (measurable_box ..)
    intro x hx y hy z h
    by_contra ne
    have lower := minSq_le (gram g) ne
    rw [← h, eval_gram, mulVec_sub] at lower
    apply lower.not_gt
    calc
      _ < ∑ _ : n, t^2 := by
        unfold dotProduct
        apply Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
        intro i _
        have X := mem_cube.mp hx i
        have Y := mem_cube.mp hy i
        rw [Pi.sub_apply, ← sq, sq_lt_sq, abs_of_pos tp, abs_lt]
        constructor <;> linarith
      _ = _ := by
        simp [e]; exact mul_div_cancel₀ _ cp.ne'
  rw [volume_box g tp.le, sub_zero, ENNReal.ofReal_le_one,
    div_le_one (abs_pos.mpr (GeneralLinearGroup.det_ne_zero _))] at v
  change (minSq (gram g) / c)^_ ≤ _
  rw [← e, pow_right_comm, det_gram, ← sq_abs g.val.det]
  exact pow_le_pow_left₀ (pow_nonneg tp.le _) v _
theorem minSq_mul_dual [Nonempty n] (p : SPD n) :
    minSq p * minSq p⁻¹ ≤ (Fintype.card n : ℝ)^2 := by
  have c : 0 < (Fintype.card n : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have h := mul_le_mul (minkowski p) (minkowski p⁻¹)
    (pow_nonneg (div_nonneg (minSq_pos _).le c.le) _) p.det_pos.le
  rw [← mul_pow, div_mul_div_comm, ← sq, mat_inv, det_nonsing_inv,
    Ring.inverse_eq_inv, mul_inv_cancel₀ p.det_pos.ne'] at h
  rw [← div_le_one (by positivity)]
  by_contra! gt
  exact (one_lt_pow₀ gt (Fintype.card_pos (α := n)).ne').not_ge h
end Conjectures.Goldbach.BsdClosurePlaceCompleteApproxAux.Frames
namespace Conjectures.Goldbach.BsdClosurePlaceCompleteApproxAux.Frames
open SPD Matrix
variable {n : Type*} [Fintype n] [DecidableEq n]
private theorem rank_det (p s : SPD n) (v t : n → ℝ) (k : ℝ)
    (h : ∀ x, s.eval x = p.eval (x + (v ⬝ᵥ x) • t) + (v ⬝ᵥ x)^2 * k) :
    s.mat.det = p.mat.det * ((1 + v ⬝ᵥ t)^2 + p⁻¹.eval v * k) := by
  let a := p.mat *ᵥ t
  let b := p.mat⁻¹ *ᵥ v
  let c := a + (p.eval t + k) • v
  let X : Matrix n (Fin 2) ℝ := Matrix.of fun i => ![t i, b i]
  let Y : Matrix (Fin 2) n ℝ := Matrix.of ![v,c]
  have h0 (i) : (p.mat * X) i 0 = a i := rfl
  have h1 (i) : (p.mat * X) i 1 = v i := by
    change (p.mat *ᵥ p.mat⁻¹ *ᵥ v) i = _
    rw [mulVec_mulVec, mat_mul_inv, one_mulVec]
  have e : s.mat = p.mat * (1 + X * Y) := by
    rw [mul_add, mul_one, ← Matrix.mul_assoc]
    ext i j
    rw [entry_eq_eval, h, h, h, Matrix.add_apply, Matrix.mul_apply,
      Fin.sum_univ_two, h0, h1]
    change _ = p.mat i j + (a i * v j + v i * c j)
    simp [eval_add, eval_smul, c, a, dotProduct_add, add_dotProduct, mulVec_smul]
    ring
  rw [e, det_mul, det_one_add_mul_comm]
  congr 1
  rw [det_fin_two]
  simp only [Matrix.add_apply]
  change (1 + v ⬝ᵥ t)*(1 + c ⬝ᵥ b) - (0 + v ⬝ᵥ b)*(0 + c ⬝ᵥ t)
    = (1 + v ⬝ᵥ t)^2 + (v ⬝ᵥ b)*k
  have ab : a ⬝ᵥ b = v ⬝ᵥ t := by
    unfold a b
    rw [dotProduct_comm, dot_swap p, mulVec_mulVec, mat_mul_inv, one_mulVec, dotProduct_comm]
  have at' : a ⬝ᵥ t = p.eval t := dotProduct_comm ..
  simp only [c, add_dotProduct, smul_dotProduct, smul_eq_mul, ab, at']
  ring
omit [DecidableEq n] in
private theorem rank_mulVec {m : Type*} (u : m → ℝ) (v x : n → ℝ) :
    vecMulVec u v *ᵥ x = (v ⬝ᵥ x) • u := by
  rw [vecMulVec_mulVec]
  ext
  exact mul_comm ..
variable {m : Type*} [Fintype m] [DecidableEq m]
private theorem exchange_det (p : SPD n) (q : SPD m) (C U : Matrix n m ℝ)
    (v : n → ℝ) (y : m → ℝ) :
    ((p.upper q C).pull (upperGL U * lowerGL (vecMulVec y v))).first.mat.det =
      p.mat.det * ((1 + v ⬝ᵥ ((C+U) *ᵥ y))^2 + p⁻¹.eval v * q.eval y) := by
  apply rank_det
  intro x
  rw [eval_first, ← pull_pull, pull_upper_upper, eval_pull]
  simp [val_lowerGL, fromBlocks_mulVec, Function.comp_def, rank_mulVec, eval_upper,
    show (fun _ : m => (0:ℝ)) = 0 from rfl, mulVec_smul, eval_smul]
def SmallFirst (E : SPD (n ⊕ m)) : Prop :=
  ∀ g : GL (n ⊕ m) ℤ, E.first.mat.det ≤ 2 * (E.pull (zg g)).first.mat.det
variable [Nonempty n]
theorem exists_smallFirst (E : SPD (n ⊕ m)) :
    ∃ g : GL (n ⊕ m) ℤ, SmallFirst (E.pull (zg g)) := by
  let f := fun g : GL (n ⊕ m) ℤ => (E.pull (zg g)).first.mat.det
  let b := (minSq E / Fintype.card n) ^ Fintype.card n
  have cp : 0 < (Fintype.card n : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have pos := div_pos (minSq_pos E) cp
  have bound (g) : b ≤ f g := by
    apply le_trans _ (minkowski _)
    refine pow_le_pow_left₀ pos.le (div_le_div_of_nonneg_right ?_ cp.le) _
    exact le_trans (minSq_pull_zg E g).symm.le (minSq_le_first _)
  have infpos : 0 < ⨅ g, f g := (pow_pos pos _).trans_le (le_ciInf bound)
  obtain ⟨g,h⟩ := exists_lt_of_ciInf_lt (show (⨅ g, f g) < 2 * ⨅ g, f g by linarith)
  refine ⟨g, fun k => h.le.trans ?_⟩
  rw [pull_pull, ← map_mul]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact ciInf_le (f := f) ⟨b, Set.forall_mem_range.mpr bound⟩ _
variable [Nonempty m]
theorem exchange (p : SPD n) (q : SPD m) (C : Matrix n m ℝ)
    (h : SmallFirst (p.upper q C)) : 1 ≤ 4 * (minSq p⁻¹ * minSq q) := by
  obtain ⟨v,⟨u,hu⟩,hv⟩ := exists_prim_min p⁻¹
  obtain ⟨y,⟨w,hw⟩,hy⟩ := exists_prim_min q
  let x := 1 + zv v ⬝ᵥ (C *ᵥ zv y)
  let U := vecMulVec ((-round x) • u) w
  have k := h (upperGL U * lowerGL (vecMulVec y v))
  rw [first_upper, map_mul, zg_upperGL, zg_lowerGL, zm_vecMulVec y v,
    exchange_det, hv, hy] at k
  have e : 1 + zv v ⬝ᵥ ((C + zm U) *ᵥ zv y) = x - round x := by
    unfold U
    rw [add_mulVec, dotProduct_add, zm_vecMulVec, rank_mulVec, dot_zv,
      dotProduct_comm w y, hw, Int.cast_one, one_smul, zv_zsmul, dotProduct_smul,
      dot_zv, hu, Int.cast_one, smul_eq_mul, mul_one, Int.cast_neg]
    simp [x, sub_eq_add_neg, add_assoc]
  rw [e, mul_left_comm] at k
  have k' := (le_of_mul_le_mul_left (le_trans (mul_one _).le k) p.det_pos)
  have sq : (x - round x)^2 ≤ (1/2 : ℝ)^2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_sub_round x) _
  linarith
theorem minSq_upper_bounds (p : SPD n) (q : SPD m) (C : Matrix n m ℝ)
    (h : SmallFirst (p.upper q C)) :
    minSq (p.upper q C) ≤ minSq p ∧
    minSq ((p.upper q C)⁻¹) ≤ minSq q⁻¹ ∧
    minSq (p.upper q C) ≤ 4 * (Fintype.card n : ℝ)^2 * minSq q ∧
    minSq ((p.upper q C)⁻¹) ≤ 4 * (Fintype.card m : ℝ)^2 * minSq p⁻¹ := by
  have e := minSq_le_first (p.upper q C)
  have f := minSq_le_second ((p.upper q C)⁻¹)
  rw [first_upper] at e
  rw [second_upper_inv] at f
  refine ⟨e, f, e.trans ?_, f.trans ?_⟩
  · have a := mul_le_mul_of_nonneg_left (exchange p q C h) (minSq_pos p).le
    have b := mul_le_mul_of_nonneg_right (minSq_mul_dual p) (minSq_pos q).le
    linear_combination a + 4*b
  · have a := mul_le_mul_of_nonneg_left (exchange p q C h) (minSq_pos q⁻¹).le
    have b := mul_le_mul_of_nonneg_right (minSq_mul_dual q) (minSq_pos p⁻¹).le
    linear_combination a + 4*b
end Conjectures.Goldbach.BsdClosurePlaceCompleteApproxAux.Frames
namespace Conjectures.Goldbach.BsdClosurePlaceCompleteApproxAux.Frames
open SPD Matrix
variable {n : Type*} [Fintype n] [DecidableEq n]
open scoped Matrix.Norms.Frobenius
theorem trace_gram (g : GL n ℝ) : (gram g).mat.trace = ‖g.val‖^2 := by
  rw [mat_gram, trace_mul_comm, frob_sq_trace]
theorem trace_inv_gram (g : GL n ℝ) : (gram g)⁻¹.mat.trace = ‖g⁻¹.val‖^2 := by
  rw [inv_gram, trace_gram, val_star, frobenius_norm_transpose]
theorem trace_pull_le (p : SPD n) (h : GL n ℝ) :
    (p.pull h).mat.trace ≤ p.mat.trace * ‖h.val‖^2 := by
  obtain ⟨g,(rfl : p = gram g)⟩ := exists_pull_one p
  rw [pull_gram, trace_gram, trace_gram, Units.val_mul, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (frobenius_norm_mul ..) _
omit [DecidableEq n] in
theorem trace_nonneg (p : SPD n) : 0 ≤ p.mat.trace :=
  p.posDef.posSemidef.trace_nonneg
private def Good (n : Type*) [Fintype n] [DecidableEq n] (B : ℝ) : Prop :=
  ∀ E : SPD n, ∃ k, minSq E⁻¹ * (E.pull (zg k)).mat.trace ≤ B ∧
    minSq E * (E.pull (zg k))⁻¹.mat.trace ≤ B
theorem frob_sq_le_of_entry (A : Matrix n n ℝ) (h : ∀ i j, |A i j| ≤ 1) :
    ‖A‖^2 ≤ (Fintype.card n : ℝ)^2 := by
  rw [frob_sq]
  calc
    _ ≤ ∑ _ : n, ∑ _ : n, (1:ℝ)^2 := Finset.sum_le_sum fun i _ =>
      Finset.sum_le_sum fun j _ => by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (h i j) _
    _ = _ := by simp [sq]
variable {m : Type*} [Fintype m] [DecidableEq m]
private theorem upper_bounds {D : ℝ} (hD : (Fintype.card (n ⊕ m) : ℝ) ≤ D)
    (p : SPD n) (q : SPD m) (C : Matrix n m ℝ) (hC : ∀ i j, |C i j| ≤ 1) :
    (p.upper q C).mat.trace ≤ (p.mat.trace + q.mat.trace) * D^2 ∧
    (p.upper q C)⁻¹.mat.trace ≤ (p⁻¹.mat.trace + q⁻¹.mat.trace) * D^2 := by
  have f (C : Matrix n m ℝ) (h : ∀ i j, |C i j| ≤ 1) : ‖(upperGL C).val‖^2 ≤ D^2 := by
    apply le_trans _ (pow_le_pow_left₀ (Nat.cast_nonneg _) hD _)
    rw [val_upperGL]
    apply frob_sq_le_of_entry
    rintro (i|i) (j|j) <;> simp [h, Matrix.one_apply] <;> split <;> simp
  have t (p : SPD n) (q : SPD m) : p.mat.trace + q.mat.trace = (p.block q).mat.trace := by
    simp [mat_block, trace]
  rw [upper, inv_pull, inv_block, inv_upperGL, t, t]
  constructor
  · exact (trace_pull_le ..).trans (mul_le_mul_of_nonneg_left (f C hC) (trace_nonneg _))
  · apply (trace_pull_le ..).trans
    apply mul_le_mul_of_nonneg_left _ (trace_nonneg _)
    rw [val_star, frobenius_norm_transpose]
    exact f _ (by simpa)
private theorem combine {D B x r s u v t : ℝ} (hx : 0 ≤ x)
    (ha : x ≤ 4 * D^2 * r) (hb : x ≤ 4 * D^2 * s)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (h : r*u ≤ B) (k : s*v ≤ B)
    (ht : t ≤ (u+v)*D^2) :
    x*t ≤ (8 * D^4)*B := by
  have a := mul_le_mul_of_nonneg_right ha hu
  have b := mul_le_mul_of_nonneg_right hb hv
  have c := add_le_add h k
  calc
    _ ≤ x*((u+v)*D^2) := mul_le_mul_of_nonneg_left ht hx
    _ ≤ _ := by
      have d := mul_le_mul_of_nonneg_right (add_le_add a b) (sq_nonneg D)
      have e := mul_le_mul_of_nonneg_right c (show 0 ≤ D^4 by positivity)
      linear_combination d + 4*e
variable [Nonempty n] [Nonempty m]
private theorem good_sum {D B : ℝ} (h1 : 1 ≤ D) (hD : (Fintype.card (n ⊕ m) : ℝ) ≤ D)
    (hn : Good n B) (hm : Good m B) :
    Good (n ⊕ m) ((8 * D^4)*B) := by
  intro E
  obtain ⟨l,hl⟩ := exists_smallFirst E
  obtain ⟨p,q,C,he⟩ := exists_upper (E.pull (zg l))
  rw [he] at hl
  obtain ⟨hpa,hqa,hqb,hpb⟩ := minSq_upper_bounds p q C hl
  obtain ⟨a,ap,ap'⟩ := hn p
  obtain ⟨b,bq,bq'⟩ := hm q
  let F := (zg a)⁻¹.val * C * (zg b).val
  let Z := Matrix.of fun i j => -round (F i j)
  have small (i) (j) : |(F+zm Z) i j| ≤ 1 := by
    simp [Z, ← sub_eq_add_neg]
    exact (abs_sub_round _).trans (by norm_num)
  obtain ⟨t,u⟩ := upper_bounds hD (p.pull (zg a)) (q.pull (zg b)) _ small
  refine ⟨l * glBlock a b * upperGL Z, ?_⟩
  rw [← minSq_inv_pull_zg E l, ← minSq_pull_zg E l, map_mul, map_mul, ← pull_pull, ← pull_pull,
    he, zg_glBlock, zg_upperGL, pull_upper_block, pull_upper_upper]
  rw [Fintype.card_sum, Nat.cast_add] at hD
  have dn := le_trans (le_add_of_nonneg_right (Nat.cast_nonneg _)) hD
  have dm := le_trans (le_add_of_nonneg_left (Nat.cast_nonneg _)) hD
  have one : 1 ≤ 4 * D^2 := one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ h1)
  constructor
  · refine combine (minSq_pos _).le (hpb.trans ?_) (hqa.trans ?_)
      (trace_nonneg _) (trace_nonneg _) ap bq t
    · apply mul_le_mul_of_nonneg_right _ (minSq_pos _).le
      gcongr
    · exact le_mul_of_one_le_left (minSq_pos _).le one
  · refine combine (minSq_pos _).le (hpa.trans ?_) (hqb.trans ?_)
      (trace_nonneg _) (trace_nonneg _) ap' bq' u
    · exact le_mul_of_one_le_left (minSq_pos _).le one
    · apply mul_le_mul_of_nonneg_right _ (minSq_pos _).le
      gcongr
omit [Nonempty n] [Nonempty m] [DecidableEq n] [DecidableEq m] in
theorem trace_relabel (p : SPD n) (e : n ≃ m) :
    (p.relabel e).mat.trace = p.mat.trace := by
  simp only [trace, diag_apply, mat_relabel, submatrix_apply]
  rw [← e.sum_comp]; simp
private theorem good_equiv (e : n ≃ m) {B : ℝ} (h : Good m B) : Good n B := by
  intro p
  obtain ⟨k,hk⟩ := h (p.relabel e)
  obtain ⟨j,rfl⟩ := (glReindex e).surjective k
  use j
  simpa only [zg_glReindex, ← relabel_pull, inv_relabel, minSq_relabel, trace_relabel] using hk
omit [Nonempty n] in
private theorem good_unique [Unique n] {B : ℝ} (hb : 1 ≤ B) : Good n B := by
  have bound (p : SPD n) : minSq p⁻¹ * p.mat.trace ≤ B := by
    have k := minSq_le p⁻¹ (x := 1) one_ne_zero
    have e : p⁻¹.mat default default * p.mat default default = 1 := by
      have h : p⁻¹.mat * p.mat = 1 := p.inv_mul_mat
      simpa [Matrix.mul_apply] using congr($h default default)
    calc
      _ ≤ p⁻¹.eval (zv 1) * p.mat.trace := mul_le_mul_of_nonneg_right k (trace_nonneg _)
      _ = 1 := by simpa [trace, eval, dotProduct, mulVec] using e
      _ ≤ _ := hb
  intro p
  use 1
  rw [map_one, pull_one]
  exact ⟨bound p, by simpa using bound p⁻¹⟩
private theorem good_fin (D : ℝ) (hd : 1 ≤ D) (k N : ℕ) (hN : 0 < N)
    (hk : N ≤ 2^k) (hD : (N : ℝ) ≤ D) :
    Good (Fin N) ((8 * D^4)^k) := by
  induction k generalizing N with
  | zero =>
    have e : N = 1 := by rw [pow_zero] at hk; omega
    subst N
    exact good_unique (by simp)
  | succ k ih =>
    by_cases e : N = 1
    · subst N
      exact good_unique (one_le_pow₀ (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hd)))
    let a := N / 2
    let b := (N+1) / 2
    have : Nonempty (Fin N) := ⟨⟨0,hN⟩⟩
    have : Nonempty (Fin a) := ⟨⟨0,by omega⟩⟩
    have : Nonempty (Fin b) := ⟨⟨0,by omega⟩⟩
    have size : Fintype.card (Fin a ⊕ Fin b) = N := by simp; omega
    rw [pow_succ] at hk
    apply good_equiv (Fintype.equivFinOfCardEq size).symm
    rw [pow_succ']
    exact good_sum hd (by rw [size]; exact hD)
      (ih a (by omega) (by omega) (le_trans (Nat.cast_le.mpr (by omega)) hD))
      (ih b (by omega) (by omega) (le_trans (Nat.cast_le.mpr (by omega)) hD))
def basisFactor (d : ℕ) : ℝ := (8 * (d:ℝ)^4)^Nat.clog 2 d
theorem basis_spd (p : SPD n) :
    ∃ k, minSq p⁻¹ * (p.pull (zg k)).mat.trace ≤ basisFactor (Fintype.card n) ∧
         minSq p * (p.pull (zg k))⁻¹.mat.trace ≤ basisFactor (Fintype.card n) := by
  have c : 0 < Fintype.card n := Fintype.card_pos
  exact good_equiv (Fintype.equivFin n)
    (good_fin _ (by exact_mod_cast c) _ _ c (Nat.le_pow_clog (by decide) _) le_rfl) p
theorem basis (g : GL n ℝ) :
    ∃ k : GL n ℤ,
      minSq (gram (star g⁻¹)) * ‖(g * zg k).val‖^2 ≤ basisFactor (Fintype.card n) ∧
      minSq (gram g) * ‖(g * zg k)⁻¹.val‖^2 ≤ basisFactor (Fintype.card n) := by
  obtain ⟨k,h,h'⟩ := basis_spd (gram g)
  rw [pull_gram, inv_gram, trace_gram] at h
  rw [pull_gram, trace_inv_gram] at h'
  exact ⟨k,h,h'⟩
end Conjectures.Goldbach.BsdClosurePlaceCompleteApproxAux.Frames
namespace Conjectures.Goldbach.BsdClosurePlaceCompleteApproxAux
open Conjectures.Bsd.SeedPlace NumberField Module Filter
section MulBounds
variable {M : Type*} [MonoidWithZero M] [Preorder M] {a b : M}
theorem om_mul_le_one_of_nonneg_right [MulPosMono M]
    (ha : a ≤ 1) (hb₀ : 0 ≤ b) (hb : b ≤ 1) : a * b ≤ 1 :=
  (mul_le_of_le_one_left hb₀ ha).trans hb
theorem om_mul_lt_one_of_left_lt [PosMulMono M]
    (ha₀ : 0 ≤ a) (ha : a < 1) (hb : b ≤ 1) : a * b < 1 :=
  (mul_le_of_le_one_right ha₀ hb).trans_lt ha
end MulBounds
section BasicSec
variable {K : Type*} [Field K]
@[simp] theorem Place.arch_abs (σ : Arch K) (x : K) :
    (Place.arch σ).abs x = ‖σ x‖ := rfl
@[simp] theorem Place.fin_abs (e : FinPlace K) (x : K) :
    (Place.fin e).abs x = ‖e.2 x‖ := rfl
variable [NumberField K] {p : Nat.Primes}
lemma cp_norm_rat (p : Nat.Primes) (x : ℚ) :
    ‖(x : Cp p)‖ = ‖(x : Padic p.val)‖ := by
  simpa using norm_algebraMap (Cp p) (x : Padic p.val)
lemma cp_norm_nat (p : Nat.Primes) (x : ℕ) :
    ‖(x : Cp p)‖ = ‖(x : Padic p.val)‖ := by simpa using cp_norm_rat p x
lemma cp_norm_int (p : Nat.Primes) (x : ℤ) :
    ‖(x : Cp p)‖ = ‖(x : Padic p.val)‖ := by simpa using cp_norm_rat p x
lemma cp_norm_nat_lt {x : ℕ} : ‖(x : Cp p)‖ < 1 ↔ p.val ∣ x := by
  rw [cp_norm_nat, lt_iff_le_and_ne]
  have h : ‖(x : Padic p.val)‖ ≤ 1 := by simpa using Padic.norm_int_le_one (p:=p.val) x
  simp [Padic.norm_natCast_eq_one_iff, p.prop.coprime_iff_not_dvd, h]
lemma cp_norm_nat_unit {x : ℕ} : ‖(x : Cp p)‖ = 1 ↔ ¬ p.val ∣ x := by
  rw [cp_norm_nat, Padic.norm_natCast_eq_one_iff, p.prop.coprime_iff_not_dvd]
lemma cp_norm_int_unit {x : ℤ} : ‖(x : Cp p)‖ = 1 ↔ ¬ (p.val : ℤ) ∣ x := by
  rw [cp_norm_int, Padic.norm_intCast_eq_one_iff,
    isCoprime_comm, (Nat.prime_iff_prime_int.mp p.prop).coprime_iff_not_dvd]
def cpInt (p : Nat.Primes) : ValuationSubring (Cp p) :=
  { carrier := {x | ‖x‖ ≤ 1}
    zero_mem' := by simp
    one_mem' := by simp, add_mem' := fun {x y} hx hy => (IsUltrametricDist.norm_add_le_max x y).trans (max_le hx hy)
    mul_mem' := fun {x y} hx hy => by
      show ‖_‖ ≤ 1
      rw [norm_mul]
      exact om_mul_le_one_of_nonneg_right hx (norm_nonneg _) hy
    neg_mem' := fun {x} hx => by simpa using hx
    mem_or_inv_mem' := fun x => by
      show ‖x‖ ≤ 1 ∨ ‖x⁻¹‖ ≤ 1
      rw [norm_inv]
      exact (le_total ‖x‖ 1).imp_right inv_le_one_of_one_le₀ }
omit [NumberField K] in
lemma finEmb_norm_le_one (v : FinEmb K p) (x : 𝓞 K) : ‖v x‖ ≤ 1 := by
  have h : IsIntegral (cpInt p) (v x) :=
    IsIntegral.map_of_comp_eq (Int.castRingHom _) v (Subsingleton.elim ..) x.property
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp h
  rw [← hy]
  exact y.2
lemma rat_integer {x : ℚ} (hx : ∀ p : Nat.Primes, ‖(x : Cp p)‖ ≤ 1) :
    ∃ z : ℤ, (z : ℚ) = x := by
  suffices x.den = 1 from ⟨_, by simpa [this] using (Rat.den_mul_eq_num x).symm⟩
  by_contra ne
  obtain ⟨q, hq, hd⟩ := Nat.exists_prime_and_dvd ne
  let p : Nat.Primes := ⟨q,hq⟩
  have hn : ¬ q ∣ x.num.natAbs := hq.coprime_iff_not_dvd.mp
    (x.reduced.symm.of_dvd_left hd)
  have eq := congrArg (fun z : ℚ => ‖(z : Cp p)‖) (Rat.den_mul_eq_num x)
  push_cast at eq
  have : ‖(x.num : Cp p)‖ = 1 := cp_norm_int_unit.mpr (by rw [← Int.dvd_natAbs]; exact_mod_cast hn)
  rw [norm_mul, this] at eq
  exact ne_of_lt (om_mul_lt_one_of_left_lt (norm_nonneg _) (cp_norm_nat_lt.mpr hd) (hx p)) eq
open Polynomial in
lemma integral_of_fin {x : K} (hx : ∀ (p : Nat.Primes) (v : FinEmb K p), ‖v x‖ ≤ 1) :
    IsIntegral ℤ x := by
  classical
  have hm := minpoly.monic (IsIntegral.of_finite ℚ x)
  suffices minpoly ℚ x ∈ lifts (algebraMap ℤ ℚ) by
    obtain ⟨P,hP⟩ := (mem_lifts _).mp this
    refine ⟨P, monic_of_injective (FaithfulSMul.algebraMap_injective ℤ ℚ) (hP.symm ▸ hm), ?_⟩
    show aeval x P = 0
    rw [← aeval_map_algebraMap ℚ, hP, minpoly.aeval]
  rw [lifts_iff_coeff_lifts]
  intro n
  apply rat_integer
  intro p
  let R := cpInt p
  suffices h : (minpoly ℚ x).map (algebraMap ℚ (Cp p)) ∈ lifts (algebraMap R (Cp p)) by
    obtain ⟨c, hc⟩ := (lifts_iff_coeff_lifts _).mp h n
    rw [coeff_map, eq_ratCast] at hc
    rw [← hc]
    exact c.2
  rw [(IsAlgClosed.splits _).eq_prod_roots_of_monic (hm.map _)]
  apply Multiset.prod_induction _ _ (fun _ _ => mul_mem) (one_mem _)
  intro b hb
  obtain ⟨z,hz,rfl⟩ := Multiset.mem_map.mp hb
  have : z ∈ (minpoly ℚ x).rootSet (Cp p) := by simpa [rootSet_def] using hz
  rw [← Algebra.IsAlgebraic.range_eval_eq_rootSet_minpoly] at this
  obtain ⟨v,rfl⟩ := this
  exact ⟨X - C (⟨_,hx p v⟩ : R), by simp⟩
def finPlaces (K : Type*) [Field K] [NumberField K] (s : Finset Nat.Primes) :
    Finset (FinPlace K) := s.sigma fun _ => Finset.univ
@[simp] lemma mem_finPlaces (s : Finset Nat.Primes) (v : FinPlace K) :
    v ∈ finPlaces K s ↔ v.1 ∈ s := by simp [finPlaces]
lemma cofinite_finPlace (P : FinPlace K → Prop) :
    (∀ᶠ v in cofinite, P v) ↔ ∀ᶠ p in cofinite, ∀ v, P ⟨p,v⟩ := by
  rw [eventually_cofinite, eventually_cofinite]
  constructor
  · intro h
    apply (h.image Sigma.fst).subset
    intro p hp
    obtain ⟨v,hv⟩ := not_forall.mp hp
    exact ⟨⟨p,v⟩,hv,rfl⟩
  · intro h
    apply (finPlaces K h.toFinset).finite_toSet.subset
    rintro ⟨p,v⟩ hp
    simp
    exact ⟨v,hp⟩
lemma cofinite_place (P : Place K → Prop) :
    (∀ᶠ v in cofinite, P v) ↔ ∀ᶠ v in cofinite, P (.fin v) := by
  constructor
  · exact fun h => Function.Injective.tendsto_cofinite (f := Place.fin)
      (fun _ _ => Place.fin.inj) |>.eventually h
  rw [eventually_cofinite, eventually_cofinite]
  intro h
  apply ((Set.finite_range Place.arch).union (h.image Place.fin)).subset
  rintro (σ|v) hv
  · exact .inl ⟨σ,rfl⟩
  · exact .inr ⟨v,hv,rfl⟩
lemma integral_multiple (x : K) :
    ∃ n : ℤ, n ≠ 0 ∧ IsIntegral ℤ ((n : K) * x) := by
  have h := (IsFractionRing.isAlgebraic_iff ℤ ℚ K).mpr (IsIntegral.of_finite ℚ x).isAlgebraic
  simpa [zsmul_eq_mul] using h.exists_integral_multiple
omit [NumberField K] in
lemma cofinite_nat_unit {n : ℕ} (hn : n ≠ 0) :
    ∀ᶠ p in cofinite, ‖(n : Cp p)‖ = 1 := by
  have h : ∀ᶠ p in cofinite, p ∉ n.primeFactors := by
    simp only [eventually_cofinite, not_not]; exact n.primeFactors.finite_toSet
  filter_upwards [Subtype.val_injective.tendsto_cofinite.eventually h] with p hp
  exact cp_norm_nat_unit.mpr fun h => hp (Nat.mem_primeFactors.mpr ⟨p.prop,h,hn⟩)
lemma cofinite_abs_le_one (x : K) :
    ∀ᶠ v : Place K in cofinite, v.abs x ≤ 1 := by
  obtain ⟨n, hn, hi⟩ := integral_multiple x
  rw [cofinite_place, cofinite_finPlace]
  filter_upwards [cofinite_nat_unit (Int.natAbs_ne_zero.mpr hn)] with p hp v
  have hu : ‖(n : Cp p)‖ = 1 := by
    rw [cp_norm_int_unit, ← Int.dvd_natAbs, Int.natCast_dvd_natCast]
    exact cp_norm_nat_unit.mp hp
  have h : ‖v (n*x)‖ ≤ 1 := finEmb_norm_le_one v ⟨_, hi⟩
  simpa [hu, norm_mul] using h
lemma cofinite_abs_eq_one {x : K} (hx : x ≠ 0) :
    ∀ᶠ v : Place K in cofinite, v.abs x = 1 := by
  filter_upwards [cofinite_abs_le_one x, cofinite_abs_le_one x⁻¹] with v h hi
  exact h.antisymm (by rwa [map_inv₀, inv_le_one₀ (v.abs.pos hx)] at hi)
end BasicSec
section WeakSec
variable {K : Type*} [Field K] [NumberField K] {p : Nat.Primes}
omit [NumberField K] in
lemma cp_p_lt (p : Nat.Primes) : ‖(p.val : Cp p)‖ < 1 := cp_norm_nat_lt.mpr dvd_rfl
abbrev FinPlace.av (v : FinPlace K) : AbsoluteValue K ℝ := (Place.fin v).abs
omit [NumberField K] in
lemma FinPlace.nontriv (v : FinPlace K) : (FinPlace.av v).IsNontrivial := by
  have h : FinPlace.av v v.1.val < 1 := by simpa [av] using cp_p_lt v.1
  exact ⟨_, fun hz => by
    have hz' := congrArg v.2 hz
    simp [v.1.prop.ne_zero] at hz', h.ne⟩
omit [NumberField K] in
lemma FinPlace.prime_eq {v w : FinPlace K} (h : (FinPlace.av v).IsEquiv (FinPlace.av w)) :
    v.1 = w.1 := by
  have h : FinPlace.av w v.1.val < 1 := h.lt_one_iff.mp (by simp [av, cp_p_lt])
  rw [av, Place.fin_abs, map_natCast, cp_norm_nat_lt] at h
  exact Subtype.ext (((Nat.prime_dvd_prime_iff_eq w.1.prop v.1.prop).mp h).symm)
omit [NumberField K] in
lemma FinPlace.av_eq {v w : FinPlace K} (h : (FinPlace.av v).IsEquiv (FinPlace.av w)) :
    FinPlace.av v = FinPlace.av w := by
  have h' := prime_eq h
  obtain ⟨c, _, hc⟩ := AbsoluteValue.isEquiv_iff_exists_rpow_eq.mp h
  have e := congrFun hc (v.1.val : K)
  simp only [av, Place.fin_abs, map_natCast] at e
  rw [h'] at e
  have hp : 0 < ‖(w.1.val : Cp w.1)‖ := norm_pos_iff.mpr (by exact_mod_cast w.1.prop.ne_zero)
  have : c = 1 := by
    apply mul_right_cancel₀ (Real.log_neg hp (cp_p_lt _)).ne
    rw [← Real.log_rpow hp, e, one_mul]
  subst c
  ext x; simpa using congrFun hc x
omit [NumberField K] in
lemma weak_basic (s : Finset (FinPlace K)) (b : s → K)
    (hb : ∀ v w : s, FinPlace.av v.val = FinPlace.av w.val → b v = b w)
    (r : s → ℝ) (hr : ∀ v, 0 < r v) :
    ∃ x, ∀ v, FinPlace.av v.val (x - b v) < r v := by
  let f (v : s) := FinPlace.av v.val
  let g := fun v => Set.rangeFactorization f v
  let S := Set.range f
  let X := (u : S) → WithAbs u.val
  let U : Set X := ⋂ v, {x | dist (x (g v)) (WithAbs.toAbs _ (b v)) < r v}
  have ho : IsOpen U := isOpen_iInter_of_finite fun _ =>
    isOpen_lt ((continuous_apply _).dist continuous_const) continuous_const
  have hg : Function.Surjective g := Set.rangeFactorization_surjective
  have hx : U.Nonempty := by
    choose j hj using hg
    refine ⟨fun u => WithAbs.toAbs _ (b (j u)), Set.mem_iInter.mpr fun v => ?_⟩
    rw [Set.mem_ofPred_eq]
    beta_reduce
    rw [hb (j (g v)) v (congrArg Subtype.val (hj (g v))), dist_self]
    exact hr _
  have hd : DenseRange (algebraMap K X) := AbsoluteValue.denseRange_algebraMap_pi
    (by rintro ⟨_,v,rfl⟩; exact FinPlace.nontriv _)
    (by rintro ⟨_,v,rfl⟩ ⟨_,w,rfl⟩ hn he; exact hn (Subtype.ext (FinPlace.av_eq he)))
  obtain ⟨x,hx⟩ := hd.exists_mem_open ho hx
  refine ⟨x, fun v => ?_⟩
  have h := Set.mem_iInter.mp hx v
  rw [Set.mem_ofPred_eq, dist_eq_norm_sub] at h
  exact h
omit [NumberField K] in
lemma cp_norm_int_le_one (p : Nat.Primes) (z : ℤ) : ‖(z : Cp p)‖ ≤ 1 :=
  cp_norm_int .. ▸ Padic.norm_int_le_one _
omit [NumberField K] in
lemma cp_norm_int_lt (p : Nat.Primes) (z : ℤ) : ‖(z : Cp p)‖ < 1 ↔ (p.val : ℤ) ∣ z := by
  rw [lt_iff_le_and_ne, eq_true (cp_norm_int_le_one _ _), true_and, ne_eq, cp_norm_int_unit, not_not]
def finRad (s : Finset Nat.Primes) : ℤ := ∏ q ∈ s, q.val
lemma p_dvd_rad (s : Finset Nat.Primes) : (p.val : ℤ) ∣ finRad s ↔ p ∈ s := by
  rw [finRad, (Nat.prime_iff_prime_int.mp p.prop).dvd_finsetProd_iff]
  constructor
  · rintro ⟨q,hq,h⟩
    have : p = q := Subtype.ext ((Nat.prime_dvd_prime_iff_eq p.prop q.prop).mp (by exact_mod_cast h))
    rwa [this]
  · exact fun h => ⟨p,h,dvd_rfl⟩
omit [NumberField K] in
lemma FinPlace.int_le (v : FinPlace K) (z : ℤ) : FinPlace.av v z ≤ 1 := by
  simp [av, cp_norm_int_le_one]
omit [NumberField K] in
lemma FinPlace.ultra (v : FinPlace K) (x y : K) :
    FinPlace.av v (x + y) ≤ max (FinPlace.av v x) (FinPlace.av v y) := by
  simp only [av, Place.fin_abs, map_add]
  exact IsUltrametricDist.norm_add_le_max ..
open Topology
lemma exists_rad_pow (s : Finset Nat.Primes) (r : FinPlace K → ℝ) (hr : ∀ v, 0 < r v) (x : K) :
    ∃ n : ℕ, ∀ v : FinPlace K, v.1 ∈ s → FinPlace.av v (↑(finRad s ^ n : ℤ) * x) < r v := by
  suffices h : ∀ᶠ n : ℕ in atTop, ∀ v ∈ finPlaces K s,
      FinPlace.av v (↑(finRad s ^ n : ℤ) * x) < r v by
    simpa only [mem_finPlaces] using h.exists
  rw [eventually_all_finset]
  intro v hv
  have h : FinPlace.av v (finRad s) < 1 := by
    rw [FinPlace.av, Place.fin_abs, map_intCast, cp_norm_int_lt, p_dvd_rad]
    exact (mem_finPlaces ..).mp hv
  have t := (tendsto_pow_atTop_nhds_zero_of_lt_one ((FinPlace.av v).nonneg _) h).mul_const
    (FinPlace.av v x)
  rw [zero_mul] at t
  simpa only [map_mul, Int.cast_pow, map_pow] using t.eventually_lt_const (hr v)
lemma out_finset {α : Type*} {P : α → Prop} (h : ∀ᶠ a in cofinite, P a) :
    ∃ s : Finset α, ∀ a, a ∉ s → P a := by
  rw [eventually_cofinite] at h
  exact ⟨h.toFinset, by simp⟩
lemma cofinite_av_le (x : K) : ∀ᶠ v : FinPlace K in cofinite, FinPlace.av v x ≤ 1 :=
  (cofinite_place _).mp (cofinite_abs_le_one x)
lemma clear_outside (s : Finset Nat.Primes) (x : K) (r : FinPlace K → ℝ) (hr : ∀ v, 0 < r v) :
    ∃ z : ℤ, (∀ p ∈ s, ‖(z : Cp p)‖ = 1) ∧
      (∀ v : FinPlace K, v.1 ∈ s → FinPlace.av v (z * x - x) < r v) ∧
      (∀ v : FinPlace K, v.1 ∉ s → FinPlace.av v (z * x) ≤ 1) := by
  classical
  obtain ⟨S,hS⟩ := out_finset ((cofinite_finPlace _).mp (cofinite_av_le x))
  let t := S \ s
  obtain ⟨n, hn⟩ := exists_rad_pow s r hr x
  obtain ⟨m, hm⟩ := exists_rad_pow t (fun _ => 1) (by simp) x
  have h : IsCoprime (finRad s) (finRad t) :=
    IsCoprime.prod_left fun p hp =>
      (Nat.prime_iff_prime_int.mp p.prop).coprime_iff_not_dvd.mpr (by simp [p_dvd_rad,t,hp])
  obtain ⟨a,b,e⟩ : IsCoprime (finRad s^(n+1)) (finRad t^m) := h.pow
  refine ⟨b * finRad t^m, ?_, ?_, ?_⟩
  · intro p hp
    rw [cp_norm_int_unit]
    intro hd
    apply (Nat.prime_iff_prime_int.mp p.prop).not_dvd_one
    rw [← e, pow_succ]
    exact dvd_add (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right ((p_dvd_rad _).mpr hp) _) _) hd
  · intro v hv
    have hz : b * finRad t ^ m = 1 + (-a * finRad s) * finRad s^n := by linear_combination e
    rw [hz, Int.cast_add, Int.cast_one, add_mul, one_mul, add_sub_cancel_left,
      Int.cast_mul, mul_assoc, map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left ((FinPlace.av v).nonneg _)
      (FinPlace.int_le v _)) (hn v hv)
  · intro v hv
    by_cases h : v.1 ∈ S
    · rw [Int.cast_mul, mul_assoc, map_mul]
      exact om_mul_le_one_of_nonneg_right (FinPlace.int_le v _) ((FinPlace.av v).nonneg _)
        (hm v (Finset.mem_sdiff.mpr ⟨h,hv⟩)).le
    · rw [map_mul]
      exact om_mul_le_one_of_nonneg_right (FinPlace.int_le v _) ((FinPlace.av v).nonneg _)
        (hS _ h _)
lemma weak_finite (s : Finset Nat.Primes) (b : FinPlace K → K)
    (hb : ∀ v w : FinPlace K, v.1 ∈ s → w.1 ∈ s → FinPlace.av v = FinPlace.av w → b v = b w)
    (r : FinPlace K → ℝ) (hr : ∀ v, 0 < r v) :
    ∃ x, (∀ v : FinPlace K, v.1 ∈ s → FinPlace.av v (x - b v) < r v) ∧
      ∀ v : FinPlace K, v.1 ∉ s → FinPlace.av v x ≤ 1 := by
  obtain ⟨x,hx⟩ := weak_basic (finPlaces K s) (fun v => b v) (fun v w =>
    hb _ _ ((mem_finPlaces ..).mp v.prop) ((mem_finPlaces ..).mp w.prop)) (fun v => r v)
    (fun _ => hr _)
  obtain ⟨z,_,h,hh⟩ := clear_outside s x r hr
  refine ⟨z * x, fun v hv => ?_, hh⟩
  rw [← sub_add_sub_cancel (z * x) x]
  exact lt_of_le_of_lt (FinPlace.ultra v ..) (max_lt (h v hv) (hx ⟨v,(mem_finPlaces ..).mpr hv⟩))
end WeakSec
section ProductSec
variable {K : Type*} [Field K] [NumberField K] {p : Nat.Primes}
open Real
lemma cp_norm_p (p : Nat.Primes) : ‖(p.val : Cp p)‖ = (p.val : ℝ)⁻¹ :=
  (cp_norm_nat ..).trans Padic.norm_p
lemma cofinite_log (x : K) :
    ∀ᶠ v : Place K in cofinite, Real.log (v.abs x) = 0 := by
  by_cases h : x = 0
  · simp [h]
  filter_upwards [cofinite_abs_eq_one h] with v hv
  simp [hv]
lemma psum_finite_basic {f : Place K → ℝ} (s : Finset (FinPlace K))
    (hf : ∀ v, v ∉ s → f (.fin v) = 0) :
    psum f = ((∑ σ, f (.arch σ)) + ∑ v ∈ s, f (.fin v)) / finrank ℚ K := by
  let a : Arch K ↪ Place K := ⟨_, fun _ _ => Place.arch.inj⟩
  let b : FinPlace K ↪ Place K := ⟨_, fun _ _ => Place.fin.inj⟩
  have hd : Disjoint (Finset.univ.map a) (s.map b) := by
    simp [Finset.disjoint_left, a, b]
  rw [psum, finsum_eq_sum_of_support_subset f
      (s := Finset.disjUnion _ _ hd),
    Finset.sum_disjUnion, Finset.sum_map, Finset.sum_map]
  · rfl
  · rintro (σ|v) h
    · simp [a]
      exact ⟨σ, rfl⟩
    · have hv : v ∈ s := by_contradiction fun h' => h (hf v h')
      simp [b]
      exact ⟨v.1, v.2, hv, rfl⟩
lemma psum_finite {f : Place K → ℝ} (s : Finset Nat.Primes)
    (hf : ∀ p, p ∉ s → ∀ v, f (.fin ⟨p,v⟩) = 0) :
    psum f = ((∑ σ, f (.arch σ)) + ∑ p ∈ s, ∑ v, f (.fin ⟨p,v⟩)) / finrank ℚ K := by
  rw [psum_finite_basic (finPlaces K s), Finset.sum_sigma']
  · rfl
  · intro v hv; exact hf _ (by simpa using hv) _
private def adel (x : ℚ) : ℝ := log |(x:ℝ)| + ∑ᶠ p, log ‖(x:Cp p)‖
lemma cofinite_rat_log (x : ℚ) : ∀ᶠ p in cofinite, log ‖(x : Cp p)‖ = 0 := by
  filter_upwards [(cofinite_finPlace _).mp ((cofinite_place _).mp (cofinite_log x))]
    with p hp
  simpa [Algebra.algebraMap_eq_smul_one] using hp (Rat.castHom _)
private lemma adel_mul {x y : ℚ} (hx : x ≠ 0) (hy : y ≠ 0) :
    adel (x*y) = adel x + adel y := by
  have h p : log ‖((x*y:ℚ):Cp p)‖ = log ‖(x:Cp p)‖ + log ‖(y:Cp p)‖ := by
    rw [Rat.cast_mul, norm_mul, log_mul] <;> simp [hx,hy]
  simp only [adel, h, finsum_add_distrib (cofinite_rat_log x) (cofinite_rat_log y)]
  rw [Rat.cast_mul, abs_mul, log_mul] <;> simp [hx,hy]
  ring
private lemma adel_nat (n : ℕ) : adel n = 0 := by
  induction n using Nat.recOnMul with
  | zero | one => simp [adel]
  | prime q hq =>
    simp only [adel, Rat.cast_natCast]
    rw [finsum_eq_single _ ⟨q,hq⟩]
    · rw [cp_norm_p (p:=⟨q,hq⟩)]
      simp
    · intro p hp
      rw [cp_norm_nat_unit.mpr, log_one]
      exact fun h => hp (Subtype.ext ((Nat.prime_dvd_prime_iff_eq p.prop hq).mp h))
  | mul a b ha hb =>
    by_cases ha0 : a = 0 <;> by_cases hb0 : b = 0 <;> simp_all [adel_mul]
private lemma adel_int (n : ℤ) : adel n = 0 := by
  cases n with
  | ofNat k => simpa using adel_nat k
  | negSucc k =>
    have h (x : ℚ) : adel (-x) = adel x := by simp [adel]
    change adel (↑(- (k+1 : ℕ) : ℤ)) = 0
    rw [Int.cast_neg, h, Int.cast_natCast, adel_nat]
lemma rat_product_formula (x : ℚ) : log |(x:ℝ)| + ∑ᶠ p, log ‖(x:Cp p)‖ = 0 := by
  by_cases hx : x = 0
  · simp [hx]
  have h := adel_mul (by exact_mod_cast x.den_ne_zero) hx (x := x.den)
  rw [x.den_mul_eq_num, adel_nat, adel_int, zero_add] at h
  exact h.symm
lemma psum_split {f : Place K → ℝ} (hf : ∀ᶠ v in cofinite, f v = 0) :
    psum f = ((∑ σ, f (.arch σ)) + ∑ᶠ p, ∑ v, f (.fin ⟨p,v⟩)) / finrank ℚ K := by
  rw [cofinite_place, cofinite_finPlace, eventually_cofinite] at hf
  have h p (hp : p ∉ hf.toFinset) : ∀ v, f (.fin ⟨p,v⟩) = 0 := by simpa using hp
  rw [psum_finite hf.toFinset h, finsum_eq_sum_of_support_subset _ (s := hf.toFinset)]
  intro p hp
  exact by_contradiction fun hn => hp (Finset.sum_eq_zero fun v _ => h p hn v)
lemma psum_log (x : K) : psum (fun v => log (v.abs x)) = 0 := by
  rw [psum_split (cofinite_log x)]
  simp -implicitDefEqProofs only [Place.arch_abs, Place.fin_abs,
    Conjectures.Bsd.ClosureSeedPlace]
  rw [Complex.norm_ratCast, rat_product_formula, zero_div]
end ProductSec
section TraceSec
variable {K : Type*} [Field K] [NumberField K] {p : Nat.Primes}
lemma rdLog_sum (s : Finset Nat.Primes) (hs : ∀ p, p ∉ s → Unram K p) :
    rdLog K = ∑ p ∈ s, diffLog K p := by
  have h := rat_product_formula (discr K)
  simp only [Rat.cast_intCast] at h
  rw [finsum_eq_sum_of_support_subset _ (s := s)] at h
  · rw [rdLog, eq_neg_of_add_eq_zero_left h]
    simp [diffLog, ← Finset.sum_div]
  · intro p hp
    by_contra hn
    exact hp (by beta_reduce; rw [cp_norm_int_unit.mpr (hs p hn), Real.log_one])
namespace PadTrace
abbrev Index (K : Type*) [Field K] [NumberField K] := Free.ChooseBasisIndex ℤ (𝓞 K)
lemma cross (y : Index K → K) :
    (Matrix.of fun i j => Algebra.traceForm ℚ K (integralBasis K i) (y j)).det =
      discr K * ((integralBasis K).toMatrix y).det := by
  rw [coe_discr, Algebra.discr, ← Matrix.det_mul]
  congr 1
  ext i j
  simp only [Matrix.of_apply, Matrix.mul_apply, Algebra.traceMatrix_apply, Basis.toMatrix_apply]
  conv => lhs; rw [← (integralBasis K).sum_repr (y j)]
  simp only [map_sum, map_smul, smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ => mul_comm ..
lemma det_le {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℚ)
    (h : ∀ i j, ‖(M i j : Cp p)‖ ≤ 1) : ‖(M.det : Cp p)‖ ≤ 1 := by
  let N := Matrix.of fun i j => (⟨_,h i j⟩ : cpInt p)
  change ‖Rat.castHom (Cp p) M.det‖ ≤ 1
  rw [RingHom.map_det]
  change ‖((algebraMap (cpInt p) (Cp p)).mapMatrix N).det‖ ≤ 1
  rw [← RingHom.map_det]
  exact N.det.prop
def IsDual (p : Nat.Primes) (y : K) : Prop :=
  ∀ x : 𝓞 K, ‖(Algebra.trace ℚ K (x * y) : Cp p)‖ ≤ 1
lemma dual_norm {y : K} (h : IsDual p y) :
    ‖(discr K : Cp p)‖ * ‖(Algebra.norm ℚ y : Cp p)‖ ≤ 1 := by
  let b := integralBasis K
  let z i := y * b i
  have hm : b.toMatrix z = Algebra.leftMulMatrix b y := by
    ext; rw [Algebra.leftMulMatrix_apply, LinearMap.toMatrix_apply]; rfl
  rw [← norm_mul, ← Rat.cast_intCast, ← Rat.cast_mul, Algebra.norm_eq_matrix_det b,
    ← hm, ← cross]
  apply det_le
  intro i j
  rw [Matrix.of_apply, Algebra.traceForm_apply, show integralBasis K i * z j = b i * b j * y by
      dsimp [z,b]; ring]
  simp only [b, integralBasis_apply]
  exact h (RingOfIntegers.basis K i * RingOfIntegers.basis K j)
end PadTrace
end TraceSec
section WeakFinSec
variable {K : Type*} [Field K] [NumberField K]
lemma weak_fin (b : FinPlace K → K)
    (hb : ∀ v w : FinPlace K, FinPlace.av v = FinPlace.av w → b v = b w)
    (r : FinPlace K → ℝ) (hr : ∀ v, 0 < r v)
    (hc : ∀ᶠ v in cofinite, b v = 0 ∧ r v = 1) :
    ∃ x, ∀ v, FinPlace.av v (x - b v) ≤ r v := by
  obtain ⟨s,hs⟩ := out_finset ((cofinite_finPlace _).mp hc)
  obtain ⟨x,h,h'⟩ := weak_finite s b (fun v w _ _ => hb v w) r hr
  refine ⟨x, fun v => ?_⟩
  by_cases hv : v.1 ∈ s
  · exact (h v hv).le
  · have hv' : b v = 0 ∧ r v = 1 := hs _ hv _
    simpa [hv'.1,hv'.2] using h' v hv
end WeakFinSec
section HartleySec
variable {K : Type*} [Field K]
def hart (σ : Arch K) : K →+ ℝ where
  toFun x := (σ x).re + (σ x).im
  map_zero' := by simp
  map_add' := by intros; simp; ring
theorem hart_def (σ : Arch K) (x : K) : hart σ x = (σ x).re + (σ x).im := rfl
theorem hart_star (σ : Arch K) (x : K) :
    hart (star σ) x = (σ x).re - (σ x).im := by
  simp [hart_def, sub_eq_add_neg]
theorem norm_sq_hart (σ : Arch K) (x : K) :
    ‖σ x‖ ^ 2 = (hart σ x ^ 2 + hart (star σ) x ^ 2) / 2 := by
  rw [hart_star, hart_def, Complex.sq_norm, Complex.normSq_apply]
  ring
theorem norm_le_hart {σ : Arch K} {x : K} {r : ℝ}
    (h : |hart σ x| ≤ r) (h' : |hart (star σ) x| ≤ r) :
    ‖σ x‖ ≤ r := by
  apply le_of_sq_le_sq _ ((abs_nonneg _).trans h)
  rw [norm_sq_hart]
  linarith [sq_le_sq' (abs_le.mp h).1 (abs_le.mp h).2,
    sq_le_sq' (abs_le.mp h').1 (abs_le.mp h').2]
variable [NumberField K]
private theorem sum_avg_star (f : Arch K → ℝ) :
    ∑ σ, f σ = ∑ σ, (f σ + f (star σ))/2 := by
  have h : ∑ σ, f (star σ) = ∑ σ, f σ := Equiv.sum_comp (star_involutive.toPerm _) f
  rw [← Finset.sum_div, Finset.sum_add_distrib, h]
  ring
theorem hart_pairing (x y : K) :
    ∑ σ : Arch K, hart σ x * hart (star σ) y = (Algebra.trace ℚ K (x*y) : ℝ) := by
  have h : (Algebra.trace ℚ K (x*y) : ℂ) = ∑ σ : Arch K, σ (x*y) := by
    simpa using (trace_eq_sum_embeddings ℂ (K := ℚ) (x := x*y)).trans
      (Equiv.sum_comp (RingHom.equivRatAlgHom K ℂ).symm (fun σ : Arch K ↦ σ (x*y)))
  rw [sum_avg_star, ← Complex.ratCast_re, h, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro σ _
  rw [star_star, hart_star, hart_star, hart_def, hart_def, map_mul, Complex.mul_re]
  ring
variable (K) in
lemma deg_cast_pos : 0 < (finrank ℚ K : ℝ) := by
  exact_mod_cast (finrank_pos (R := ℚ) (M := K))
end HartleySec
section APISec
variable {K : Type*} [Field K] [NumberField K] {p : Nat.Primes}
open Real
lemma diffLog_nonneg (K : Type*) [Field K] [NumberField K] (p : Nat.Primes) :
    0 ≤ diffLog K p := by
  rw [diffLog, cp_norm_int]
  exact div_nonneg (neg_nonneg.mpr (log_nonpos (norm_nonneg _) (Padic.norm_int_le_one _)))
    (by positivity)
lemma cofinite_unram (K : Type*) [Field K] [NumberField K] :
    ∀ᶠ p in cofinite, Unram K p := by
  filter_upwards [cofinite_nat_unit (Int.natAbs_ne_zero.mpr (discr_ne_zero K))] with p hp
  rw [Unram, ← Int.dvd_natAbs, Int.natCast_dvd_natCast]
  exact cp_norm_nat_unit.mp hp
end APISec
section DivisorSec
variable {K : Type*} [Field K] [NumberField K] {p : Nat.Primes}
lemma psum_add {f g : Place K → ℝ} (hf : ∀ᶠ v in cofinite, f v = 0)
    (hg : ∀ᶠ v in cofinite, g v = 0) :
    psum (fun v => f v + g v) = psum f + psum g := by
  rw [psum, finsum_add_distrib hf hg, add_div]; rfl
open Real
namespace Divisor
section
omit [NumberField K]
lemma injective : Function.Injective (α := Divisor K) Divisor.val := by
  rintro ⟨⟩ ⟨⟩ h
  cases h
  rfl
lemma ext {a b : Divisor K} (h : ∀ v, a v = b v) : a = b :=
  injective (funext h)
instance : Zero (Divisor K) := ⟨{
  val := fun _ => 0
  cofinite := by simp
  consistent := by simp
  realized := fun _ => ⟨1, by simp⟩
}⟩
instance : Add (Divisor K) := ⟨fun a b => {
  val := fun v => a v + b v
  cofinite := by filter_upwards [a.cofinite, b.cofinite]; simp +contextual
  consistent := by intro _ _ h; rw [a.consistent h, b.consistent h]
  realized := by
    intro v
    obtain ⟨x,hx⟩ := a.realized v
    obtain ⟨y,hy⟩ := b.realized v
    exact ⟨x*y, by rw [map_mul, norm_mul, hx, hy, exp_add]⟩
}⟩
instance : Neg (Divisor K) := ⟨fun a => {
  val := fun v => -a v
  cofinite := by simpa using a.cofinite
  consistent := by intro _ _ h; rw [a.consistent h]
  realized := by
    intro v
    obtain ⟨x,hx⟩ := a.realized v
    exact ⟨x⁻¹, by rw [map_inv₀, norm_inv, hx, exp_neg]⟩
}⟩
variable (a b : Divisor K) (v : Place K)
@[simp] lemma zero_apply : (0 : Divisor K) v = 0 := rfl
@[simp] lemma add_apply : (a+b) v = a v + b v := rfl
@[simp] lemma neg_apply : (-a) v = -a v := rfl
instance : AddCommGroup (Divisor K) :=
  { nsmul := nsmulRec
    zsmul := zsmulRec
    zero_add := by intros; apply Divisor.ext; intro v; simp, add_zero := by intros; apply Divisor.ext; intro v; simp, add_assoc := by intros; apply Divisor.ext; intro v; simp [add_assoc], add_comm := by intros; apply Divisor.ext; intro v; simp [add_comm]
    neg_add_cancel := by intros; apply Divisor.ext; intro v; simp }
def eval (v : Place K) : Divisor K →+ ℝ where
  toFun a := a v
  map_zero' := rfl
  map_add' _ _ := rfl
@[simp] lemma eval_apply : eval v a = a v := rfl
@[simp] lemma sub_apply : (a-b) v = a v - b v := map_sub (eval v) a b
instance : LE (Divisor K) := ⟨fun a b => a.val ≤ b.val⟩
instance : LT (Divisor K) := ⟨fun a b => a.val < b.val⟩
instance : Max (Divisor K) := ⟨fun a b => {
  val := fun v => max (a v) (b v)
  cofinite := by filter_upwards [a.cofinite, b.cofinite]; simp +contextual
  consistent := by intro _ _ h; rw [a.consistent h, b.consistent h]
  realized := by
    intro v
    rcases max_choice (a (.fin v)) (b (.fin v)) with h|h
    · rw [h]; exact a.realized v
    · rw [h]; exact b.realized v
}⟩
instance : Min (Divisor K) := ⟨fun a b => {
  val := fun v => min (a v) (b v)
  cofinite := by filter_upwards [a.cofinite, b.cofinite]; simp +contextual
  consistent := by intro _ _ h; rw [a.consistent h, b.consistent h]
  realized := by
    intro v
    rcases min_choice (a (.fin v)) (b (.fin v)) with h|h
    · rw [h]; exact a.realized v
    · rw [h]; exact b.realized v
}⟩
instance : Lattice (Divisor K) :=
  injective.lattice _ .rfl .rfl (fun _ _ => rfl) (fun _ _ => rfl)
instance : IsOrderedAddMonoid (Divisor K) :=
  Function.Injective.isOrderedAddMonoid Divisor.val (fun _ _ => rfl) .rfl
@[simp] lemma sup_apply : (a ⊔ b) v = max (a v) (b v) := rfl
lemma arch_fin_ne (σ : Arch K) (w : FinPlace K) :
    (Place.arch σ).abs ≠ (Place.fin w).abs := by
  intro h
  have : (w.1.val : ℝ) = (w.1.val : ℝ)⁻¹ := by
    simpa [cp_norm_p] using congr($h (w.1.val : K))
  have hgt : (1:ℝ) < w.1.val := by exact_mod_cast w.1.prop.one_lt
  exact ((inv_lt_one_of_one_lt₀ hgt).trans hgt).ne' this
def Cost (a : Divisor K) (x : K) := ∀ v : Place K, v.abs x ≤ exp (a v)
@[simp] lemma cost_zero : Cost a 0 := fun v => by rw [map_zero]; positivity
lemma Cost.mul {a b : Divisor K} {x y : K} (hx : Cost a x) (hy : Cost b y) :
    Cost (a+b) (x*y) := by
  intro v
  rw [map_mul, add_apply, exp_add]
  exact mul_le_mul (hx v) (hy v) (v.abs.nonneg _) (exp_pos _).le
end
def degree : Divisor K →+ ℝ where
  toFun a := psum a
  map_zero' := by simp [psum]
  map_add' a b := psum_add a.cofinite b.cofinite
lemma deg_def (a : Divisor K) : a.deg = psum a := rfl
@[simp] lemma degree_apply (a : Divisor K) : degree a = a.deg := rfl
@[simp] lemma deg_add (a b : Divisor K) : (a+b).deg = a.deg + b.deg := map_add degree a b
@[simp] lemma deg_neg (a : Divisor K) : (-a).deg = -a.deg := map_neg degree a
@[simp] lemma deg_sub (a b : Divisor K) : (a-b).deg = a.deg - b.deg := map_sub degree a b
def prin (x : K) : Divisor K where
  val v := log (v.abs x)
  cofinite := cofinite_log x
  consistent := by intro _ _ h; rw [h]
  realized v := by
    by_cases h : x = 0
    · exact ⟨1, by simp [h]⟩
    · exact ⟨x, (exp_log ((Place.fin v).abs.pos h)).symm⟩
lemma prin_apply (x : K) (v : Place K) : prin x v = log (v.abs x) := rfl
@[simp] lemma prin_zero : prin (0:K) = 0 := by apply Divisor.ext; intro v; simp [prin_apply]
@[simp] lemma deg_prin (x : K) : (prin x).deg = 0 := psum_log x
def arch' (r : ℝ) : Divisor K where
  val
    | .arch _ => r
    | .fin _ => 0
  cofinite := (cofinite_place _).mpr (Eventually.of_forall fun _ => rfl)
  consistent := by
    rintro (σ|v) (τ|w) h
    · rfl
    · exact (arch_fin_ne _ _ h).elim
    · exact (arch_fin_ne _ _ h.symm).elim
    · rfl
  realized _ := ⟨1, by simp⟩
def arch : ℝ →+ Divisor K where
  toFun := arch'
  map_zero' := by apply Divisor.ext; intro v; cases v <;> rfl
  map_add' x y := by apply Divisor.ext; intro v; cases v <;> simp [arch']
@[simp] lemma arch_arch (r : ℝ) (σ : Arch K) : arch r (.arch σ) = r := rfl
@[simp] lemma arch_fin (r : ℝ) (v : FinPlace K) : arch r (.fin v) = 0 := rfl
@[simp] lemma deg_arch (r : ℝ) : (arch (K := K) r).deg = r := by
  rw [deg_def, psum_finite ∅ (by simp)]
  simp [Arch, Embeddings.card, Module.finrank_pos.ne']
lemma log_nat_nonneg (n : ℕ) : 0 ≤ log n := by
  rcases n with _|n
  · simp
  · exact log_nonneg (by exact_mod_cast Nat.succ_pos n)
end Divisor
end DivisorSec
section LatticeSec
variable {K : Type*} [Field K] [NumberField K] {p : Nat.Primes}
open Real
namespace AdFrame
def lat (a : Divisor K) : Submodule ℤ K :=
  { carrier := {x | ∀ v : FinPlace K, FinPlace.av v x ≤ exp (a (.fin v))}
    zero_mem' := fun v => by rw [map_zero]; positivity, add_mem' := fun hx hy v => (FinPlace.ultra v ..).trans (max_le (hx v) (hy v))
    smul_mem' := fun z x hx v => by
      rw [zsmul_eq_mul, map_mul]
      exact (mul_le_of_le_one_left ((FinPlace.av v).nonneg _) (FinPlace.int_le v _)).trans (hx v) }
lemma mem_zero {x : K} : x ∈ lat 0 ↔ IsIntegral ℤ x := by
  constructor
  · intro hx
    exact integral_of_fin fun p v => by simpa [FinPlace.av] using hx ⟨p,v⟩
  · intro hx v
    have h : ‖v.2 x‖ ≤ 1 := finEmb_norm_le_one v.2 ⟨x, hx⟩
    simpa [FinPlace.av] using h
omit [NumberField K] in
lemma mul_mem_lat {a b : Divisor K} {x y : K} (hx : x ∈ lat a) (hy : y ∈ lat b) :
    x * y ∈ lat (a + b) := by
  intro v
  rw [map_mul, Divisor.add_apply, exp_add]
  exact mul_le_mul (hx v) (hy v) ((FinPlace.av v).nonneg _) (exp_pos _).le
def zeroEquiv : lat (0 : Divisor K) ≃ₗ[ℤ] 𝓞 K where
  toFun x := ⟨_,mem_zero.mp x.prop⟩
  invFun x := ⟨_,mem_zero.mpr x.prop⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl
omit [NumberField K] in
lemma av_eq_of_lt {v : FinPlace K} {x y : K} (h : FinPlace.av v (x - y) < FinPlace.av v y) :
    FinPlace.av v x = FinPlace.av v y := by
  apply le_antisymm
  · exact (sub_add_cancel x y) ▸ (FinPlace.ultra v ..).trans (max_le h.le le_rfl)
  · have t := FinPlace.ultra v (y - x) x
    rw [sub_add_cancel, ← neg_sub x y, AbsoluteValue.map_neg] at t
    exact (le_max_iff.mp t).resolve_left h.not_ge
lemma realizes (a : Divisor K) (p : Nat.Primes) :
    ∃ x ∈ lat a, x ≠ 0 ∧ ∀ v : FinEmb K p, ‖v x‖ = exp (a (.fin ⟨p,v⟩)) := by
  classical
  obtain ⟨s,hs⟩ := out_finset ((cofinite_finPlace _).mp ((cofinite_place _).mp a.cofinite))
  let r (v : FinPlace K) := exp (a (.fin v))
  let b (v : FinPlace K) := Classical.epsilon fun x => (FinPlace.av v) x = r v
  obtain ⟨x,hx,hx'⟩ := weak_finite (insert p s) b (by
    intro v w _ _ h; unfold b r; rw [h,a.consistent h]) r (fun _ => exp_pos _)
  have he (v : FinPlace K) (hv : v.1 ∈ insert p s) : (FinPlace.av v) x = r v := by
    have hb : (FinPlace.av v) (b v) = r v := Classical.epsilon_spec (a.realized v)
    exact (av_eq_of_lt ((hx v hv).trans_eq hb.symm)).trans hb
  refine ⟨x,fun v => ?_,?_,fun v => he ⟨p,v⟩ (by simp)⟩
  · by_cases hv : v.1 ∈ insert p s
    · exact (he v hv).le
    · have : a (.fin v) = 0 := hs _ (fun h => hv (Finset.mem_insert_of_mem h)) _
      rw [this, exp_zero]
      exact hx' v hv
  · rintro rfl
    obtain ⟨v⟩ := (inferInstance : Nonempty (FinEmb K p))
    exact (exp_pos _).ne ((map_zero _).symm.trans (he ⟨p,v⟩ (by simp)))
lemma inject (a b : Divisor K) :
    ∃ f : lat a →ₗ[ℤ] lat b, Function.Injective f := by
  obtain ⟨x,hx,hne,_⟩ := realizes (b - a) ⟨2,Nat.prime_two⟩
  let f : lat a →ₗ[ℤ] K := (LinearMap.mulLeft ℤ x).comp (lat a).subtype
  refine ⟨f.codRestrict _ (fun y => ?_), fun _ _ h =>
    Subtype.ext (mul_left_cancel₀ hne (congrArg Subtype.val h))⟩
  change x * ↑y ∈ lat b
  simpa using mul_mem_lat hx y.prop
abbrev Chart (a : Divisor K) := Basis (Arch K) ℤ (lat a)
lemma card_arch : Fintype.card (Arch K) = finrank ℚ K := Embeddings.card ..
lemma chart_exists (a : Divisor K) : Nonempty (Chart a) := by
  obtain ⟨f,hf⟩ := inject a 0
  obtain ⟨g,hg⟩ := inject 0 a
  have : Module.Finite ℤ (lat (0 : Divisor K)) :=
    Module.Finite.of_injective zeroEquiv.toLinearMap zeroEquiv.injective
  have := Module.Finite.of_injective _ hf
  have e := le_antisymm (LinearMap.finrank_le_finrank_of_injective hf)
    (LinearMap.finrank_le_finrank_of_injective hg)
  rw [zeroEquiv.finrank_eq, RingOfIntegers.rank] at e
  let b := Free.chooseBasis ℤ (lat a)
  exact ⟨b.reindex (Fintype.equivOfCardEq (by rw [card_arch, ← finrank_eq_card_basis b,e]))⟩
def Polar (a : Divisor K) (y : K) : Prop :=
  ∀ x : lat a, ∃ z : ℤ, Algebra.traceForm ℚ K x y = z
lemma polar_vector {a : Divisor K} (b : Chart a) (v : Arch K → ℤ) :
    ∃ y, Polar a y ∧ ∀ i, Algebra.traceForm ℚ K (b i) y = v i := by
  classical
  have h : LinearIndependent ℚ (fun i => (b i : K)) :=
    (LinearIndependent.iff_fractionRing ℤ ℚ).mp
      (b.linearIndependent.map' (lat a).subtype (by simp))
  let c := basisOfLinearIndependentOfCardEqFinrank h card_arch
  have hc (i) : c i = b i := by simp [c, basisOfLinearIndependentOfCardEqFinrank]
  let y := ∑ j, (v j : ℚ) • c.traceDual j
  have e (i) : Algebra.traceForm ℚ K (b i) y = v i := by
    rw [← hc]
    simp only [y, map_sum, map_smul, Algebra.traceForm_apply, Basis.trace_mul_traceDual]
    simp
  refine ⟨y,fun x => ⟨∑ i, b.repr x i * v i, ?_⟩,e⟩
  let f := (((Algebra.traceForm ℚ K).flip y).restrictScalars ℤ).comp (lat a).subtype
  change f x = _
  conv => lhs; rw [← b.sum_repr x, map_sum]
  have ef (i) : f (b i) = v i := e i
  simp only [map_smul, ef, zsmul_eq_mul, Int.cast_sum, Int.cast_mul]
def Healthy (a : Divisor K) (x : K) : Prop :=
  ∀ p : Nat.Primes, - (finrank ℚ K : ℝ) * diffLog K p ≤
    ∑ v : FinEmb K p, (a - Divisor.prin x) (.fin ⟨p,v⟩)
lemma healthy_of_mem {a : Divisor K} {x : K} (hx : x ≠ 0) (h : x ∈ lat a) : Healthy a x := by
  intro p
  calc
    _ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (deg_cast_pos K).le) (diffLog_nonneg ..)
    _ ≤ _ := Finset.sum_nonneg fun v _ => sub_nonneg.mpr
      ((log_le_iff_le_exp ((Place.fin _).abs.pos hx)).mpr (h ⟨p,v⟩))
lemma healthy_of_polar {a : Divisor K} {y : K} (hy : y ≠ 0) (h : Polar a y) :
    Healthy (-a) y := by
  intro p
  obtain ⟨x,hx,hne,he⟩ := realizes a p
  have hd : PadTrace.IsDual p (x * y) := by
    intro t
    have hm : t * x ∈ lat a := by simpa using mul_mem_lat (x := (t:K)) (mem_zero.mpr t.prop) hx
    obtain ⟨z,hz⟩ := h ⟨_,hm⟩
    change Algebra.trace ℚ K (t * x * y) = z at hz
    rw [← mul_assoc, hz, Rat.cast_intCast]
    exact cp_norm_int_le_one ..
  have hdet := PadTrace.dual_norm hd
  have h₁ : 0 < ‖(discr K : Cp p)‖ := norm_pos_iff.mpr (by exact_mod_cast discr_ne_zero K)
  have h₂ : 0 < ‖(Algebra.norm ℚ (x*y) : Cp p)‖ := norm_pos_iff.mpr (Rat.cast_ne_zero.mpr
    (Algebra.norm_ne_zero_iff.mpr (mul_ne_zero hne hy)))
  have hlog := log_nonpos (mul_pos h₁ h₂).le hdet
  rw [log_mul h₁.ne' h₂.ne'] at hlog
  rw [neg_mul, diffLog, mul_div_cancel₀ _ (deg_cast_pos K).ne', neg_neg]
  apply le_trans (le_neg_iff_add_nonpos_right.mpr hlog)
  rw [← Conjectures.Bsd.ClosureSeedPlace, ← Finset.sum_neg_distrib]
  refine (Finset.sum_congr rfl (fun v _ => ?_)).le
  rw [map_mul, norm_mul, he, log_mul (exp_pos _).ne'
      (norm_ne_zero_iff.mpr ((map_ne_zero _).mpr hy)), log_exp]
  rw [Divisor.sub_apply, Divisor.neg_apply, Divisor.prin_apply, Place.fin_abs]
  ring
lemma arch_min {a : Divisor K} {x : K} (hx : x ≠ 0) (h : Healthy a x) :
    ∃ σ : Arch K, exp (-a.deg - rdLog K) ≤ exp (-a (.arch σ)) * ‖σ x‖ := by
  let d := a - Divisor.prin x
  obtain ⟨s,hs⟩ := out_finset ((cofinite_unram K).and
    ((cofinite_finPlace _).mp ((cofinite_place _).mp d.cofinite)))
  have hsum := Finset.sum_le_sum (s := s) fun p _ => h p
  rw [← Finset.mul_sum, ← rdLog_sum s (fun p hp => (hs p hp).1)] at hsum
  have hdeg := psum_finite (f := d.val) s (fun p hp => (hs p hp).2)
  unfold d at hdeg
  rw [← Divisor.deg_def, Divisor.deg_sub, Divisor.deg_prin, sub_zero,
    eq_div_iff (deg_cast_pos K).ne'] at hdeg
  have hav : ∑ σ, d (.arch σ) ≤ ∑ _σ : Arch K, (a.deg + rdLog K) := by
    rw [Finset.sum_const, Finset.card_univ, card_arch, nsmul_eq_mul]
    unfold d; linarith
  obtain ⟨σ,_,hσ⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty hav
  rw [show d = a - Divisor.prin x from rfl, Divisor.sub_apply, Divisor.prin_apply, Place.arch_abs] at hσ
  use σ
  rw [← exp_log (norm_pos_iff.mpr ((map_ne_zero σ).mpr hx)), ← exp_add, exp_le_exp]
  linarith
open Conjectures.Goldbach.BsdClosurePlaceCompleteApproxAux.Frames Matrix Classical
variable {a : Divisor K}
def coord (a : Divisor K) (σ : Arch K) : K →+ ℝ where
  toFun x := exp (-a (.arch σ)) * hart σ x
  map_zero' := by simp
  map_add' _ _ := by simp [mul_add]
omit [NumberField K] in
lemma coord_def (a : Divisor K) (σ : Arch K) (x : K) :
    coord a σ x = exp (-a (.arch σ)) * hart σ x := rfl
def mat (b : Chart a) : Matrix (Arch K) (Arch K) ℝ := .of fun σ i => coord a σ (b i)
lemma mat_vec (b : Chart a) (v : Arch K → ℤ) :
    mat b *ᵥ zv v = fun σ => coord a σ (b.equivFun.symm v) := by
  ext σ
  simp [mulVec,dotProduct,mat,zv,Basis.equivFun_symm_apply,mul_comm]

  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← zsmul_eq_mul, ← zsmul_eq_mul, map_zsmul]
omit [NumberField K] in
lemma arch_abs_star (σ : Arch K) :
    (Place.arch (star σ)).abs = (Place.arch σ).abs := by ext; simp
omit [NumberField K] in
lemma star_apply (a : Divisor K) (σ : Arch K) : a (.arch (star σ)) = a (.arch σ) :=
  a.consistent (arch_abs_star _)
lemma coord_pair (a : Divisor K) (x y : K) :
    ∑ σ, coord a σ x * coord (-a) (star σ) y = (Algebra.traceForm ℚ K x y : ℝ) := by
  rw [Algebra.traceForm_apply, ← hart_pairing]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [coord_def, coord_def, Divisor.neg_apply, neg_neg, star_apply, mul_mul_mul_comm,
    ← exp_add, neg_add_cancel, exp_zero, one_mul]
lemma mat_polar (b : Chart a) (v : Arch K → ℤ) :
    ∃ y, Polar a y ∧ (mat b)ᵀ *ᵥ (fun σ => coord (-a) (star σ) y) = zv v := by
  obtain ⟨y,h,e⟩ := polar_vector b v
  refine ⟨y,h,funext fun i => ?_⟩
  simpa [e, mulVec, dotProduct, mat] using coord_pair a (b i) y
lemma mat_unit (b : Chart a) : IsUnit (mat b) := by
  choose y _ h using fun j : Arch K => mat_polar b (fun i => if i = j then 1 else 0)
  rw [isUnit_iff_isUnit_det, ← det_transpose, ← isUnit_iff_isUnit_det, isUnit_iff_exists_inv]
  refine ⟨.of (fun σ j => coord (-a) (star σ) (y j)), ?_⟩
  ext i j
  simpa [mulVec,dotProduct,Matrix.mul_apply,Matrix.one_apply] using congrFun (h j) i
def gl (b : Chart a) : GL (Arch K) ℝ := (mat_unit b).unit
lemma change_chart (b : Chart a) (k : GL (Arch K) ℤ) :
    ∃ c : Chart a, gl c = gl b * Frames.zg k := by
  let e := (GeneralLinearGroup.toLin k).toLinearEquiv
  let c : Chart a := (Pi.basisFun ℤ _).map (e.trans b.equivFun.symm)
  refine ⟨c,Units.ext ?_⟩
  ext σ j
  have he : e (Pi.basisFun ℤ _ j) = fun i => k.val i j := by
    change k.val *ᵥ _ = _
    ext; simp
  have hc : c j = b.equivFun.symm (fun i => k.val i j) := by
    rw [← he]; exact Basis.map_apply ..
  change coord a σ (c j) = _
  rw [hc]
  exact congrFun (mat_vec b _).symm σ
omit [NumberField K] in
lemma norm_scaled (a : Divisor K) (σ : Arch K) (x : K) (B : ℝ)
    (h : |coord a σ x| ≤ B) (h' : |coord a (star σ) x| ≤ B) :
    exp (-a (.arch σ)) * ‖σ x‖ ≤ B := by
  rw [coord_def, abs_mul, abs_of_pos (exp_pos _)] at h h'
  rw [star_apply] at h'
  rw [← le_div_iff₀' (exp_pos _)] at h h' ⊢
  exact norm_le_hart h h'
lemma dot_lower {x : K} (hx : x ≠ 0) (h : Healthy a x) (w : Arch K → ℝ)
    (hw : ∀ σ, ∃ i, coord a σ x = w i) :
    exp (-a.deg - rdLog K) ^ 2 ≤ w ⬝ᵥ w := by
  obtain ⟨σ,hσ⟩ := arch_min hx h
  have hb (τ : Arch K) : |coord a τ x| ≤ ‖w‖ := by
    obtain ⟨i,hi⟩ := hw τ
    rw [hi]
    exact norm_le_pi_norm w i
  apply le_trans _ (sup_sq_le_dot w)
  exact pow_le_pow_left₀ (exp_pos _).le (hσ.trans (norm_scaled a σ x _ (hb _) (hb _))) _
lemma primal (b : Chart a) :
    exp (-a.deg - rdLog K) ^ 2 ≤ minSq (gram (gl b)) := by
  apply le_minSq
  intro v hv
  rw [eval_gram, show (gl b).val = mat b from rfl, mat_vec]
  let x := b.equivFun.symm v
  have hx : (x : K) ≠ 0 := fun h => (map_ne_zero_iff _ b.equivFun.symm.injective |>.mpr hv)
    (Subtype.ext h)
  exact dot_lower hx (healthy_of_mem hx x.prop) _ fun σ => ⟨σ,rfl⟩
lemma dual (b : Chart a) :
    exp (a.deg - rdLog K) ^ 2 ≤ minSq (gram (star (gl b)⁻¹)) := by
  apply le_minSq
  intro v hv
  obtain ⟨y,hy,e⟩ := mat_polar b v
  have hn : y ≠ 0 := by
    rintro rfl
    apply hv
    apply zv_injective
    rw [← e]; ext; simp [mulVec,dotProduct]
  have hinv : (star (gl b)⁻¹).val * (mat b)ᵀ = 1 := by
    change star ((gl b)⁻¹).val * ((gl b).val)ᵀ = _
    simp [star_eq_conjTranspose, ← transpose_mul]
  rw [eval_gram, ← e, mulVec_mulVec, hinv, one_mulVec,
    show a.deg = -(-a).deg by simp]
  exact dot_lower hn (healthy_of_polar hn hy) _ fun σ => ⟨star σ,by simp⟩
open scoped Matrix.Norms.Frobenius
lemma factor_bound (n : ℕ) (hn : 0 < n) :
    basisFactor n ≤ exp (20 * (1 + log n)^2) := by
  have hp : 0 < (n : ℝ) := by exact_mod_cast hn
  have hl := Divisor.log_nat_nonneg n
  have hc : (Nat.clog 2 n : ℝ) ≤ 2 * (1 + log n) := by
    cases e : Nat.clog 2 n with
    | zero => simp only [Nat.cast_zero]; linarith
    | succ k =>
      have hk : (2 : ℝ)^k ≤ n := by exact_mod_cast
        (Nat.pow_lt_of_lt_clog (show k < Nat.clog 2 n by omega)).le
      have h := log_le_log (by positivity) hk
      rw [log_pow] at h
      rw [Nat.cast_succ]
      linarith [mul_le_mul_of_nonneg_left (one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2))
        (Nat.cast_nonneg (α := ℝ) k)]
  unfold basisFactor
  rw [← log_le_iff_le_exp (by positivity), log_pow, log_mul (by positivity) (by positivity),
    log_pow]
  calc
    _ ≤ (2 * (1 + log n)) * (10 * (1 + log n)) := by
      apply mul_le_mul hc
      · norm_num; linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<8)]
      · have : 0 ≤ log 8 := log_nonneg (by norm_num)
        positivity
      · positivity
    _ = _ := by ring
def flatCost (K : Type*) [Field K] [NumberField K] :=
  10 * (1 + log (finrank ℚ K))^2 + rdLog K
lemma entry_bound (g : Matrix (Arch K) (Arch K) ℝ) (r : ℝ)
    (h : exp (r - rdLog K)^2 * ‖g‖^2 ≤ basisFactor (Fintype.card (Arch K)))
    (i j : Arch K) : |g i j| ≤ exp (flatCost K - r) := by
  have e : (g i j)^2 ≤ ‖g‖^2 := by
    rw [SPD.frob_sq]
    exact le_trans (Finset.single_le_sum (f := fun j => (g i j)^2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ j)) (Finset.single_le_sum (f := fun i => ∑ j, g i j ^ 2)
         (fun _ _ => by positivity) (Finset.mem_univ i))
  apply le_of_sq_le_sq _ (exp_pos _).le
  rw [sq_abs]
  apply e.trans
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos (exp_pos (r - rdLog K)))
  refine h.trans ?_
  rw [card_arch, ← exp_nat_mul, ← exp_nat_mul, ← exp_add]
  apply (factor_bound _ finrank_pos).trans
  apply le_of_eq; congr 1; unfold flatCost; push_cast; ring
lemma reduced (a : Divisor K) :
    ∃ b : Chart a, (∀ i j, |mat b i j| ≤ exp (flatCost K - a.deg)) ∧
      ∀ i j, |(gl b)⁻¹.val i j| ≤ exp (flatCost K - -a.deg) := by
  obtain ⟨b⟩ := chart_exists a
  obtain ⟨k,h,h'⟩ := Frames.basis (gl b)
  obtain ⟨c,hc⟩ := change_chart b k
  rw [← hc] at h h'
  exact ⟨c,entry_bound (gl c).val _
      ((mul_le_mul_of_nonneg_right (dual b) (sq_nonneg _)).trans h),
    entry_bound _ _ ((mul_le_mul_of_nonneg_right (primal b) (sq_nonneg _)).trans h')⟩
private lemma round_avoid {ι : Type*} [Nonempty ι] {X : Type*} {f : (ι → ℤ) → X}
    (h : Function.Injective f) (x : X) (y : ι → ℝ) :
    ∃ v, f v ≠ x ∧ ∀ i, |(v i : ℝ) - y i| ≤ 1 := by
  let v i := ⌊y i⌋
  by_cases hv : f v = x
  · refine ⟨v + 1, fun he => ?_, fun i => ?_⟩
    · simpa using h (he.trans hv.symm)
    · simp [v,abs_le]
      constructor <;> linarith [Int.floor_le (y i), Int.lt_floor_add_one (y i)]
  · exact ⟨v,hv,fun i => by
      simp [v,abs_le]
      constructor <;> linarith [Int.floor_le (y i), Int.lt_floor_add_one (y i)]⟩
lemma round_arch (a : Divisor K) (ha : adelicCost K ≤ a.deg) (x : K) (y : Arch K → ℝ) :
    ∃ t : lat a, (t : K) ≠ x ∧ ∀ i, |coord a i t - y i| ≤ 1 := by
  obtain ⟨b,hb,_⟩ := reduced a
  let z := (gl b)⁻¹.val *ᵥ y
  have hz : mat b *ᵥ z = y := by
    change (gl b).val *ᵥ (_ *ᵥ _) = _
    simp [mulVec_mulVec]
  obtain ⟨v,hne,hv⟩ := round_avoid (Subtype.val_injective.comp b.equivFun.symm.injective) x z
  refine ⟨b.equivFun.symm v,hne,fun i => ?_⟩
  have e := mulVec_sub (mat b) (Frames.zv v) z
  rw [hz,mat_vec] at e
  change |((fun i => coord a i (b.equivFun.symm v)) - y) i| ≤ 1
  rw [← e]
  simp only [mulVec,dotProduct,Pi.sub_apply]
  calc
    _ ≤ ∑ _ : Arch K, exp (flatCost K - a.deg) :=
      (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun j _ => by
        rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _) (hv j)).trans (hb i j))
    _ ≤ 1 := by
      rw [Finset.sum_const, Finset.card_univ, card_arch, nsmul_eq_mul,
        ← exp_log (deg_cast_pos K), ← exp_add, exp_le_one_iff]
      unfold flatCost
      unfold adelicCost at ha
      nlinarith [Divisor.log_nat_nonneg (finrank ℚ K)]
lemma approx (a : Divisor K) (ha : adelicCost K ≤ a.deg)
    (b : Place K → K) (hb : ∀ᶠ v in cofinite, b v = 0)
    (hb' : ∀ {v w : Place K}, v.abs = w.abs → b v = b w) :
    ∃ x ≠ 0, ∀ v : Place K, v.abs (x - b v) ≤ exp (a v) := by
  obtain ⟨x,hx⟩ := weak_fin (fun v => b (.fin v)) (fun _ _ => hb')
    (fun v => exp (a (.fin v))) (fun _ => exp_pos _) (by
      simpa using (cofinite_place _).mp (hb.and a.cofinite))
  obtain ⟨t,hne,ht⟩ := round_arch a ha (-x) (fun σ => coord a σ (b (.arch σ) - x))
  have he (σ) : |coord a σ (t + x - b (.arch σ))| ≤ 1 := by
    rw [show t + x - b (.arch σ) = (t : K) - (b (.arch σ) - x) by abel, map_sub]
    exact ht σ
  refine ⟨t + x,mt eq_neg_of_add_eq_zero_left hne,?_⟩
  rintro (σ | v)
  · have h' := he (star σ)
    rw [hb' (arch_abs_star _)] at h'
    have h := norm_scaled _ _ _ _ (he σ) h'
    rwa [exp_neg, inv_mul_le_iff₀ (exp_pos _), mul_one] at h
  · rw [add_sub_assoc]
    exact (FinPlace.ultra v ..).trans (max_le (t.prop v) (hx v))
end AdFrame
end LatticeSec
section NumDenSec
variable {F : Type*} [Field F] [NumberField F]
open Real
lemma Divisor.small (a : Divisor F) (ha : adelicCost F ≤ a.deg) :
    ∃ x ≠ 0, Divisor.Cost a x := by
  simpa only [Divisor.Cost, sub_zero] using AdFrame.approx a ha (fun _ => 0) (by simp) (by simp)
end NumDenSec
end Conjectures.Goldbach.BsdClosurePlaceCompleteApproxAux
end
theorem Conjectures.Goldbach.BsdClosurePlaceCompleteApprox : (by classical exact ∀ {K : Type*} [Field K] [NumberField K] (a : Conjectures.Bsd.SeedPlace.Divisor K), Conjectures.Bsd.SeedPlace.adelicCost K ≤ a.deg → ∀ (b : Conjectures.Bsd.SeedPlace.Place K → K), (∀ᶠ v in Filter.cofinite, b v = 0) → (∀ {v w : Conjectures.Bsd.SeedPlace.Place K}, v.abs = w.abs → b v = b w) → ∃ x : K, x ≠ 0 ∧ ∀ v : Conjectures.Bsd.SeedPlace.Place K, v.abs (x - b v) ≤ Real.exp (a v)) := by
  intro K _ _ a ha b hb hb'
  exact Conjectures.Goldbach.BsdClosurePlaceCompleteApproxAux.AdFrame.approx a ha b hb hb'
