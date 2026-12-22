import Conjectures.Kourovka.LaurentElementaryGeneration.FareyBase

noncomputable section
namespace LaurentSteps.Farey
open Polynomial Matrix

def atQ (z : ℚ) : Poly →+* ℚ := eval₂RingHom (Int.castRingHom ℚ) z

def Value (z : ℚ) (x : F) (a : ℚ) : Prop :=
  ∃ p q : Poly, atQ z q ≠ 0 ∧ x * inc q = inc p ∧ a * atQ z q = atQ z p

namespace Value
variable {z a b : ℚ} {x y : F}

theorem poly (z : ℚ) (p : Poly) : Value z (inc p) (atQ z p) :=
  ⟨p, 1, by simp, by simp, by simp⟩
theorem int (z : ℚ) (a : ℤ) : Value z a a := by
  simpa using poly z (a : Poly)
theorem zero (z : ℚ) : Value z 0 0 := by simpa using int z 0
theorem one (z : ℚ) : Value z 1 1 := by simpa using int z 1
theorem variable_t (z : ℚ) : Value z t z := by simpa [t,atQ] using poly z X

theorem unique (h : Value z x a) (k : Value z x b) : a = b := by
  obtain ⟨p,q,hq,eh,ev⟩ := h
  obtain ⟨u,v,hv,eu,ew⟩ := k
  have eq : p*v = u*q := by
    apply inc_inj
    rw [map_mul, map_mul, ← eh, ← eu]
    ring
  have e := congrArg (atQ z) eq
  rw [map_mul, map_mul, ← ev, ← ew] at e
  apply mul_right_cancel₀ (mul_ne_zero hq hv)
  linear_combination e

theorem ne (h : Value z x a) (ha : a ≠ 0) : x ≠ 0 := by
  intro e
  subst x
  exact ha (h.unique (zero z))

theorem mul (h : Value z x a) (k : Value z y b) : Value z (x*y) (a*b) := by
  obtain ⟨p,q,hq,eh,ev⟩ := h
  obtain ⟨u,v,hv,eu,ew⟩ := k
  refine ⟨p*u, q*v, by simpa using mul_ne_zero hq hv, ?_, ?_⟩
  · rw [map_mul, map_mul, ← eh, ← eu]
    ring
  · rw [map_mul, map_mul, ← ev, ← ew]
    ring

theorem sum (h : Value z x a) (k : Value z y b) : Value z (x+y) (a+b) := by
  obtain ⟨p,q,hq,eh,ev⟩ := h
  obtain ⟨u,v,hv,eu,ew⟩ := k
  refine ⟨p*v + u*q, q*v, by simpa using mul_ne_zero hq hv, ?_, ?_⟩
  · rw [map_mul, map_add, map_mul, map_mul, ← eh, ← eu]
    ring
  · rw [map_mul, map_add, map_mul, map_mul, ← ev, ← ew]
    ring

theorem neg (h : Value z x a) : Value z (-x) (-a) := by
  simpa using (int z (-1)).mul h
theorem sub (h : Value z x a) (k : Value z y b) : Value z (x-y) (a-b) := by
  simpa [sub_eq_add_neg] using h.sum k.neg

theorem inv (h : Value z x a) (ha : a ≠ 0) : Value z x⁻¹ a⁻¹ := by
  have hx := h.ne ha
  obtain ⟨p,q,hq,eh,ev⟩ := h
  refine ⟨q,p,?_,?_,?_⟩
  · rw [← ev]; exact mul_ne_zero ha hq
  · rw [← eh, inv_mul_cancel_left₀ hx]
  · rw [← ev, inv_mul_cancel_left₀ ha]

theorem div (h : Value z x a) (k : Value z y b) (hb : b ≠ 0) :
    Value z (x/y) (a/b) := by
  simpa [div_eq_mul_inv] using h.mul (k.inv hb)
theorem pow (h : Value z x a) (n : ℕ) : Value z (x^n) (a^n) := by
  induction n with
  | zero => simpa using one z
  | succ n ih => simpa [pow_succ] using ih.mul h
end Value

abbrev Q₂ := Mat ℚ
def intoQ (B : I₂) : Q₂ := B.map (Int.castRingHom ℚ)

def Evaluate (z : ℚ) (A : R₂) (B : Q₂) : Prop :=
  ∀ i j, Value z (A i j) (B i j)

def Project (z : ℚ) (A : R₂) (B : I₂) : Prop :=
  ∃ q : ℚ, q ≠ 0 ∧ Evaluate z A (q • intoQ B)

variable {z : ℚ} {A B : R₂} {X Y : Q₂} {U V : I₂}

theorem Evaluate.unique (h : Evaluate z A X) (k : Evaluate z A Y) : X = Y := by
  ext i j
  exact (h i j).unique (k i j)

theorem Evaluate.mul (h : Evaluate z A X) (k : Evaluate z B Y) :
    Evaluate z (A*B) (X*Y) := by
  intro i j
  simp only [Matrix.mul_apply, Fin.sum_univ_two]
  exact ((h i 0).mul (k 0 j)).sum ((h i 1).mul (k 1 j))

theorem Evaluate.smul {x : F} {a : ℚ} (h : Evaluate z A X) (hx : Value z x a) :
    Evaluate z (x • A) (a • X) := by
  intro i j
  simp only [Matrix.smul_apply, smul_eq_mul]
  exact hx.mul (h i j)

theorem Evaluate.polynomial (z : ℚ) (A : Mat Poly) :
    Evaluate z (A.map inc) (A.map (atQ z)) := fun i j => Value.poly z (A i j)

theorem Evaluate.lift (z : ℚ) (A : I₂) : Evaluate z (liftZ A) (intoQ A) :=
  fun i j => Value.int z (A i j)

theorem intoQ_mul (A B : I₂) : intoQ (A*B) = intoQ A * intoQ B := by
  ext i j; simp [intoQ, Matrix.mul_apply]

theorem Project.mul (h : Project z A U) (k : Project z B V) :
    Project z (A*B) (U*V) := by
  obtain ⟨a,ha,ea⟩ := h
  obtain ⟨b,hb,eb⟩ := k
  refine ⟨a*b,mul_ne_zero ha hb, ?_⟩
  simpa only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, intoQ_mul, mul_comm b a] using ea.mul eb

theorem Project.of_exact (h : Evaluate z A (intoQ U)) : Project z A U :=
  ⟨1,one_ne_zero,by simpa using h⟩
theorem Project.fixed (z : ℚ) (U : I₂) : Project z (liftZ U) U :=
  of_exact (Evaluate.lift z U)

theorem Project.diag {x : F} {j : ℤ} (h : Value z x j) :
    Project z (diag₁ x) (d₁ j) := by
  apply of_exact
  intro i k
  fin_cases i <;> fin_cases k <;> simp [diag₁, d₁, intoQ]
  · exact h
  · exact Value.zero z
  · exact Value.zero z
  · exact Value.one z

theorem Project.inverse_diag {x : F} {j : ℤ} (h : Value z x j) (hj : j ≠ 0) :
    Project z (diag₁ x⁻¹) (d₂ j) := by
  have e : (j : ℚ) ≠ 0 := by exact_mod_cast hj
  refine ⟨(j : ℚ)⁻¹, inv_ne_zero e, ?_⟩
  intro i k
  fin_cases i <;> fin_cases k <;> simp [diag₁, d₂, intoQ, e]
  · exact h.inv e
  · exact Value.zero z
  · exact Value.zero z
  · exact Value.one z

theorem Project.collapse {s : F} (h : Value z s 0) :
    Project z (diag₂ s) proj := by
  apply of_exact
  intro i k
  fin_cases i <;> fin_cases k <;> simp [diag₂, proj, intoQ]
  · exact Value.one z
  · exact Value.zero z
  · exact Value.zero z
  · exact h

theorem Project.vanish (h : Project z A U) (k : Evaluate z A 0) : U = 0 := by
  obtain ⟨a,ha,ea⟩ := h
  have e := ea.unique k
  ext i j
  have h₁ := congrArg (fun M : Q₂ => M i j) e
  simpa [intoQ,ha] using h₁

end LaurentSteps.Farey
