import Mathlib

theorem Conjectures.Bsd.ClosureSupRcExistsOfUpper : (by classical exact ∀ {G : Type*} [AddCommGroup G] (f : G → ℝ), f 0 = 0 → (∀ x y, f (x + y) + f (x - y) ≤ 2 * (f x + f y)) → ∀ (safe : G → Prop), (∀ x, safe x → safe (x + x)) → (∀ x, safe x → f (x + x) = 4 * f x) → ∀ (B : ℝ), (∀ x, 4 * f x - B ≤ f (x + x)) → ∃ q : G → ℝ, (∀ x y, q (x + y) + q (x - y) = 2 * (q x + q y)) ∧ (∀ x, f x - B ≤ q x ∧ q x ≤ f x) ∧ ∀ x, safe x → q x = f x) := by
  intro G _ f f0 P safe stable good B low
  have B0 : 0 ≤ B := by
    have l := low 0
    simp only [add_zero,f0] at l
    linarith
  let u (x : G) (n : ℕ) := f ((2^n : ℕ) • x) / 4^n
  have dup (x : G) (n : ℕ) :
      (2^(n+1) : ℕ) • x = (2^n : ℕ) • x + (2^n : ℕ) • x := by
    rw [pow_succ,mul_two,add_smul]
  have anti (x) : Antitone (u x) := by
    apply antitone_nat_of_succ_le
    intro n
    have h := P ((2^n : ℕ) • x) ((2^n : ℕ) • x)
    rw [sub_self,f0] at h
    unfold u
    rw [dup,pow_succ]
    field_simp
    linarith
  have below (x) (n) : f x - B ≤ u x n := by
    have aux : (f x - B) * 4^n + B ≤ f ((2^n : ℕ) • x) := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [dup,pow_succ]
        linarith [low ((2^n : ℕ) • x)]
    exact (le_div_iff₀ (by positivity : (0 : ℝ) < 4^n)).mpr (by linarith)
  let q (x : G) := ⨅ n, u x n
  have conv (x) : Filter.Tendsto (u x) Filter.atTop (nhds (q x)) := by
    apply tendsto_atTop_ciInf (anti x)
    exact ⟨f x - B, by rintro _ ⟨n,rfl⟩; exact below x n⟩
  have twice (x) : q (x+x) = 4 * q x := by
    refine tendsto_nhds_unique (conv _) ?_
    have shifted := (Filter.tendsto_add_atTop_iff_nat 1).mpr (conv x)
    apply (shifted.const_mul (4:ℝ)).congr'
    apply Filter.Eventually.of_forall
    intro n
    change 4 * u x (n+1) = u (x+x) n
    unfold u
    rw [dup,pow_succ,smul_add]
    field_simp
  have upper (x y) : q (x+y) + q (x-y) ≤ 2 * (q x + q y) := by
    refine le_of_tendsto_of_tendsto ((conv _).add (conv _))
      (((conv _).add (conv _)).const_mul (2:ℝ)) (Filter.Eventually.of_forall fun n => ?_)
    change u (x+y) n + u (x-y) n ≤ 2 * (u x n + u y n)
    unfold u
    rw [smul_add,smul_sub]
    field_simp
    linarith [P ((2^n : ℕ) • x) ((2^n : ℕ) • y)]
  refine ⟨q,?_,?_,?_⟩
  · intro x y
    have l := upper (x+y) (x-y)
    rw [show x+y+(x-y) = x+x by abel, show x+y-(x-y) = y+y by abel,twice,twice] at l
    linarith [upper x y]
  · intro x
    constructor
    · exact le_of_tendsto_of_tendsto tendsto_const_nhds (conv x)
        (Filter.Eventually.of_forall (below x))
    · have l := le_of_tendsto_of_tendsto (conv x) tendsto_const_nhds
        (Filter.Eventually.of_forall fun n => anti x (Nat.zero_le n))
      simpa [u] using l
  · intro x hx
    refine tendsto_nhds_unique (conv x) ?_
    apply tendsto_const_nhds.congr'
    apply Filter.Eventually.of_forall
    intro n
    have eq : safe ((2^n : ℕ) • x) ∧ f ((2^n : ℕ) • x) = f x * 4^n := by
      induction n with
      | zero => simp [hx]
      | succ n ih =>
        rw [dup,pow_succ,good _ ih.1,ih.2]
        exact ⟨stable _ ih.1, by ring⟩
    exact (eq_div_iff (by positivity : (4:ℝ)^n ≠ 0)).mpr eq.2.symm
