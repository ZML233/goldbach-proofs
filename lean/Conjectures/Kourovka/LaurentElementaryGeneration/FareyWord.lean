import Conjectures.Kourovka.LaurentElementaryGeneration.FareyLevel

noncomputable section
namespace LaurentSteps.Farey
open Matrix Polynomial

inductive Word (S : Set F) (s : F) : R₂ → Prop
  | old {A : R₂} (h : Gen S A) : Word S s A
  | cons {A B : R₂} (g : Gen S A) (w : Word S s B) : Word S s (A * diag₂ s * B)

variable {S : Set F} {s : F} {A B : R₂} {z : ℚ} {U V : I₂}

theorem Word.prepend (h : Gen S A) (k : Word S s B) : Word S s (A*B) := by
  cases k with
  | old g => exact .old (h.mul g)
  | cons g w =>
    rw [← mul_assoc, ← mul_assoc]
    exact .cons (h.mul g) w

theorem Word.product (h : Word S s A) (k : Word S s B) : Word S s (A*B) := by
  induction h with
  | old g => exact Word.prepend g k
  | cons g w ih =>
    rw [mul_assoc]
    exact .cons g ih

theorem word_expand (hs : s ≠ 0) (h : Gen (insert s S) A) :
    ∃ n : ℕ, Word S s (s^n • A) := by
  induction h with
  | fixed M hu =>
    exact ⟨0,by simpa using (Word.old (s:=s) (Gen.fixed (S:=S) M hu))⟩
  | @pos x hx =>
    refine ⟨0, ?_⟩
    rw [pow_zero, one_smul]
    rcases hx with rfl|g
    · have e : swap * diag₂ x * swap = diag₁ x := by
        rw [← swap_diag₁, ← mul_assoc, ← mul_assoc, swap_sq, one_mul, mul_assoc,
          swap_sq, mul_one]
      rw [← e]
      exact .cons gen_W (.old gen_W)
    · exact .old (Gen.pos g)
  | @neg x hx =>
    rcases hx with rfl|g
    · refine ⟨1,?_⟩
      have e : x • diag₁ x⁻¹ = 1 * diag₂ x * 1 := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [diag₁,diag₂,hs]
      rw [pow_one,e]
      exact .cons gen_one (.old gen_one)
    · exact ⟨0,by simpa using (Word.old (s:=s) (Gen.neg g))⟩
  | mul _ _ ih jh =>
    obtain ⟨a,p⟩ := ih
    obtain ⟨b,q⟩ := jh
    refine ⟨a+b,?_⟩
    rw [pow_add,← smul_smul,← Matrix.mul_smul,← Matrix.smul_mul]
    exact p.product q

theorem project_left (hd : U.det ≠ 0) (h : V ≠ 0) : U * V ≠ 0 := by
  intro e
  have t := congrArg (fun M : I₂ => U.adjugate * M) e
  change U.adjugate * (U*V) = U.adjugate * 0 at t
  rw [← mul_assoc, adjugate_mul, mul_zero, Matrix.smul_mul, one_mul] at t
  exact (smul_ne_zero hd h) t

theorem project_right (hd : U.det ≠ 0) : proj * U ≠ 0 := by
  intro e
  have ha := congrArg (fun M : I₂ => M 0 0) e
  have hb := congrArg (fun M : I₂ => M 0 1) e
  simp [proj,Matrix.mul_apply,Fin.sum_univ_two] at ha hb
  exact hd (by simp [det_fin_two,ha,hb])

theorem projection_step (h : U 0 0 ≠ 0) (hV : proj * V ≠ 0) :
    proj * (U * proj * V) ≠ 0 := by
  have e : proj * U * proj = (U 0 0) • proj := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [proj,Matrix.mul_apply,Fin.sum_univ_two,vecMul,dotProduct]
  rw [← mul_assoc, ← mul_assoc, e, Matrix.smul_mul]
  exact smul_ne_zero h hV

theorem compress_pair (hs : s ≠ 0) (h : Fits S s B U) (hz : U 0 0 = 0) :
    ∃ C : R₂, Gen S C ∧ diag₂ s * B * diag₂ s = s • C := by
  have g := h W W_unit 1 (by simp)
    (show (1*U*W) 0 1 = 0 by simp [W,Matrix.mul_apply,Fin.sum_univ_two,hz])
  rw [lift_one, one_mul, lift_W] at g
  refine ⟨_,g.mul gen_W,?_⟩
  have e : s • (swap * diag₂ s⁻¹ * swap) = diag₂ s := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [diag₂,swap,hs]
  rw [inside]
  simp only [mul_assoc]
  rw [← mul_assoc swap, ← Matrix.mul_smul, ← Matrix.mul_smul, e]

structure Clean (S : Set F) (s : F) (z : ℚ) (M : R₂) : Prop where
  shape : ∃ (A B : R₂) (U V : I₂), Gen S A ∧ Word S s B ∧
    Project z A U ∧ Fits S s A U ∧ U.det ≠ 0 ∧ Project z B V ∧
    proj * V ≠ 0 ∧ M = A * diag₂ s * B

def Shorter (S : Set F) (s : F) (M : R₂) : Prop :=
  ∃ A : R₂, Word S s A ∧ M = s • A

theorem sift (h : Low S s) (hz : Value z s 0) (hl : Levels S s) (w : Word S s A) :
    Shorter S s A ∨ Gen S A ∨ Clean S s z A := by
  induction w with
  | old g => exact Or.inr (Or.inl g)
  | @cons A B g w ih =>
    obtain ⟨U,hu,eu,fu⟩ := levels_compatible h hz hl g
    rcases ih with ⟨C,wc,eq⟩ | b | b
    · refine Or.inl ⟨_,.cons g wc, ?_⟩
      rw [eq, Matrix.mul_smul]
    · obtain ⟨V,hv,ev,_⟩ := levels_compatible h hz hl b
      exact Or.inr (Or.inr ⟨A,B,U,V,g,w,eu,fu,hu,ev,project_right hv,rfl⟩)
    obtain ⟨C,E,P,Q,gc,we,ep,fp,_,eq,hq,he⟩ := b.shape
    by_cases he₀ : P 0 0 = 0
    · obtain ⟨H,gh,hh⟩ := compress_pair h.nz fp he₀
      refine Or.inl ⟨A*H*E, Word.prepend (g.mul gh) we, ?_⟩
      rw [he,← Matrix.smul_mul,← Matrix.mul_smul,← hh]
      simp only [mul_assoc]
    · have eb : Project z B (P*proj*Q) := by
        rw [he]
        exact (ep.mul (Project.collapse hz)).mul eq
      exact Or.inr (Or.inr ⟨A,B,U,P*proj*Q,g,w,eu,fu,hu,eb,projection_step he₀ hq,rfl⟩)

theorem Word.regular (h : Low S s) (hz : Value z s 0) (hl : Levels S s) (w : Word S s A) :
    ∃ Y : Q₂, Evaluate z A Y := by
  induction w with
  | old g =>
    obtain ⟨_,_,⟨_,_,e⟩,_⟩ := levels_compatible h hz hl g
    exact ⟨_,e⟩
  | cons g _ ih =>
    obtain ⟨_,_,⟨_,_,e⟩,_⟩ := levels_compatible h hz hl g
    obtain ⟨_,_,k⟩ := Project.collapse hz
    obtain ⟨_,b⟩ := ih
    exact ⟨_,(e.mul k).mul b⟩

theorem value_of_shorter (h : Low S s) (hz : Value z s 0) (hl : Levels S s)
    (w : Shorter S s A) : Evaluate z A 0 := by
  obtain ⟨B,g,rfl⟩ := w
  obtain ⟨_,e⟩ := Word.regular h hz hl g
  simpa using e.smul hz

theorem project_of_clean (hz : Value z s 0) (w : Clean S s z A) :
    ∃ B : I₂, B ≠ 0 ∧ B.det = 0 ∧ Project z A B := by
  obtain ⟨_,_,U,V,_,_,eu,_,hu,ev,hv,rfl⟩ := w.shape
  refine ⟨U*proj*V,?_,?_,(eu.mul (Project.collapse hz)).mul ev⟩
  · rw [mul_assoc]; exact project_left hu hv
  · rw [det_mul,det_mul]
    simp [proj,det_fin_two]

theorem project_singular {X : Q₂} (h : Project z A U) (g : Evaluate z A X)
    (hd : U.det = 0) : X.det = 0 := by
  obtain ⟨a,_,e⟩ := h
  rw [g.unique e, det_smul]
  have hf : (intoQ U).det = 0 := by
    simpa [intoQ,det_fin_two] using congrArg (Int.castRingHom ℚ) hd
  rw [hf,mul_zero]

theorem remove_unit (h : Low S s) (hz : Value z s 0) (hl : Levels S s)
    {X : Q₂} (g : Evaluate z A X) (hd : X.det ≠ 0)
    (w : Gen (insert s S) A) : Gen S A := by
  obtain ⟨n,hw⟩ := word_expand h.nz w
  clear w
  induction n with
  | zero =>
    rw [pow_zero,one_smul] at hw
    rcases sift h hz hl hw with b | b | b
    · have e := g.unique (value_of_shorter h hz hl b)
      exact (hd (by rw [e]; simp)).elim
    · exact b
    obtain ⟨_,_,d,p⟩ := project_of_clean hz b
    exact (hd (project_singular p g d)).elim
  | succ n ih =>
    have he : Evaluate z (s^(n+1) • A) 0 := by
      simpa using g.smul (hz.pow (n+1))
    rcases sift h hz hl hw with b | b | b
    · obtain ⟨B,wB,e⟩ := b
      rw [pow_succ',← smul_smul] at e
      rw [← smul_right_injective _ h.nz e] at wB
      exact ih wB
    · obtain ⟨_,h₁,p,_⟩ := levels_compatible h hz hl b
      exact (h₁ (by rw [p.vanish he]; simp)).elim
    obtain ⟨_,h₁,_,p⟩ := project_of_clean hz b
    exact (h₁ (p.vanish he)).elim

end LaurentSteps.Farey
