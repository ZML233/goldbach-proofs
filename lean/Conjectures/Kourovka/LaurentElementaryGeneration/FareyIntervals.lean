import Conjectures.Kourovka.LaurentElementaryGeneration.FareyWord

noncomputable section
namespace LaurentSteps.Farey
open Matrix Polynomial

def Regular (A : R₂) : Prop :=
  ∀ z : ℚ, z ≠ 0 → ∃ B : Q₂, Evaluate z A B ∧ B.det ≠ 0

theorem regular_poly (A : Mat Poly) (n : ℕ) (h : A.det = X^n) : Regular (A.map inc) := by
  intro z hz
  refine ⟨_,Evaluate.polynomial z A,?_⟩
  have e : (A.map (atQ z)).det = z^n := by
    simpa [det_fin_two,atQ] using congrArg (atQ z) h
  rw [e]
  exact pow_ne_zero _ hz

def Rod (S : Set F) (x : F) : Prop := Gen S (diag₁ x) ∧ Gen S (diag₁ x⁻¹)

variable {S T : Set F} {A : R₂} {x y : F}

theorem Rod.mem (h : x ∈ S) : Rod S x := ⟨Gen.pos h,Gen.neg h⟩
theorem Rod.mul (h : Rod S x) (k : Rod S y) : Rod S (x*y) := by
  rw [Rod, (Commute.all x y).mul_inv, ← diag₁_mul, ← diag₁_mul]
  exact ⟨h.1.mul k.1,h.2.mul k.2⟩
theorem Rod.inv (h : Rod S x) : Rod S x⁻¹ :=
  ⟨h.2,by rw [inv_inv]; exact h.1⟩
theorem Rod.div (h : Rod S x) (k : Rod S y) : Rod S (x/y) := by
  rw [div_eq_mul_inv]
  exact h.mul k.inv
theorem Rod.one : Rod S 1 := by
  simp only [Rod,inv_one,diag₁_one]
  exact ⟨gen_one,gen_one⟩
theorem Rod.neg (h : Rod S x) : Rod S (-x) := by
  have hu : Gen S (diag₁ (-1)) := by
    simpa [lift_d₁] using (show Gen S (liftZ (d₁ (-1))) from
      Gen.fixed _ (by simp [d₁,det_fin_two]))
  have h₁ : Rod S (-1) := ⟨hu,by simpa⟩
  simpa using h₁.mul h
theorem Rod.unsigned (h : Rod S (-x)) : Rod S x := by simpa using h.neg
theorem change_rods (h : ∀ x ∈ S, Rod T x) (g : Gen S A) : Gen T A :=
  gen_induce h g

def Interval (x : F) (n : ℕ) : Set F :=
  {y | ∃ i : ℕ, i ≤ n ∧ y = x + i}

def PositiveInterval (x : F) (n : ℕ) : Set F :=
  {y | ∃ i : ℕ, 0 < i ∧ i ≤ n ∧ y = x + i}

theorem interval_reduce (reg : Regular A) {n : ℕ} {z : ℚ} (hz : z ≠ 0)
    (hx : x ≠ 0) (he : Value z x 0) (g : Gen (Interval x (n+1)) A) :
    Gen (Interval (x+1) n) A := by
  let S := PositiveInterval x (n+1)
  have h : Low S x := by
    refine ⟨hx,?_,⟨1,by omega,by omega,by simp [add_comm]⟩⟩
    rintro y ⟨i,hi,_,rfl⟩
    have e : Value z (x+i) (i:ℚ) := by simpa using value_form he 1 i
    exact e.ne (by positivity)
  have hl : Levels S x := by
    rintro y ⟨i,hi,hij,rfl⟩
    refine ⟨1,i,hi,by simp,?_⟩
    intro p hp hpi
    exact ⟨x+p,1,⟨p,hp.pos,by omega,rfl⟩,by simp⟩
  have h₁ : Interval x (n+1) ⊆ insert x S := by
    rintro y ⟨i,hi,rfl⟩
    by_cases e : i = 0
    · simp [e]
    exact Or.inr ⟨i,by omega,hi,rfl⟩
  have h₂ : S ⊆ Interval (x+1) n := by
    rintro y ⟨i,hi,hij,rfl⟩
    refine ⟨i-1,by omega,?_⟩
    rw [Nat.cast_sub (by omega : 1 ≤ i)]
    ring
  obtain ⟨_,eg,dg⟩ := reg z hz
  exact gen_mono h₂ (remove_unit h he hl eg dg (gen_mono h₁ g))

def Direction (u : F) : Prop :=
  Value 0 u 0 ∧ ∀ k : ℕ, 0 < k → ∃ z : ℚ, z ≠ 0 ∧ Value z u (k:ℚ)

theorem strip (reg : Regular A) (hu : Direction x) (m n : ℕ)
    (g : Gen (Interval (x-m) (n+m)) A) : Gen (Interval x n) A := by
  induction m with
  | zero => simpa using g
  | succ k ih =>
    have hp : 0 < k+1 := Nat.succ_pos _
    obtain ⟨z,hz,he⟩ := hu.2 _ hp
    have hval (w : ℚ) : Value w ((k+1:ℕ):F) ((k+1:ℕ):ℚ) := by
      simpa using Value.int w ((k+1:ℕ):ℤ)
    have hx : x - ((k+1:ℕ):F) ≠ 0 := (hu.1.sub (hval 0)).ne (by
      rw [zero_sub]; exact neg_ne_zero.mpr (by positivity))
    have h₀ : Value z (x-((k+1:ℕ):F)) 0 := by simpa using he.sub (hval z)
    have t := interval_reduce reg (n:=n+k) hz hx h₀ g
    rw [Nat.cast_succ,show x-((k:F)+1)+1=x-k by ring] at t
    exact ih t

theorem integral_units (reg : Regular A) (n : ℕ)
    (g : Gen (Interval (t-n) (n+n)) A) : Gen {t} A := by
  have ht : Direction t := by
    refine ⟨Value.variable_t _,?_⟩
    intro k hk
    exact ⟨k,by positivity,Value.variable_t _⟩
  have hn : Direction (-t) := by
    refine ⟨by simpa using (Value.variable_t 0).neg,?_⟩
    intro k hk
    exact ⟨-(k:ℚ),by exact neg_ne_zero.mpr (by positivity),
      by simpa using (Value.variable_t (-(k:ℚ))).neg⟩
  have gm := strip reg ht n n g
  have g' : Gen (Interval (-t-n) (0+n)) A := by
    apply change_rods _ gm
    rintro y ⟨i,hi,rfl⟩
    apply Rod.unsigned
    apply Rod.mem
    refine ⟨n-i,by omega,?_⟩
    rw [Nat.cast_sub hi]
    ring
  have gf := strip reg hn n 0 g'
  apply change_rods _ gf
  rintro y ⟨i,hi,rfl⟩
  have e : i = 0 := by omega
  simp only [e, Nat.cast_zero,add_zero]
  exact (Rod.mem (Set.mem_singleton t)).neg

end LaurentSteps.Farey
