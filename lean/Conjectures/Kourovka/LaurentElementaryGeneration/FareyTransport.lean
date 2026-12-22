import Conjectures.Kourovka.LaurentElementaryGeneration.FareyKernel

noncomputable section
namespace LaurentSteps.Farey
open Matrix

variable {S : Set F} {s : F} {M N : R₂} {A B : I₂}

theorem gen_unit (hn : ∀ x ∈ S, x ≠ 0) (g : Gen S M) : IsUnit M.det := by
  induction g with
  | fixed A h => exact Matrix.isUnit_det_of_right_inverse (lift_right h)
  | pos h => exact Matrix.isUnit_det_of_right_inverse (diag₁_right (hn _ h))
  | neg h => exact Matrix.isUnit_det_of_right_inverse (diag₁_left (hn _ h))
  | mul _ _ ih jh => rw [det_mul]; exact ih.mul jh

theorem gen_left_cancel (hn : ∀ x ∈ S, x ≠ 0) (h : Gen S M)
    (g : Gen S (M*N)) : Gen S N := by
  have p := (gen_inv hn h).mul g
  rw [← mul_assoc, Matrix.nonsing_inv_mul M (gen_unit hn h), one_mul] at p
  exact p

theorem center (A : I₂) :
    ∃ P : I₂, IsUnit P.det ∧ (P*A) 0 1 = 0 := by
  suffices h : ∀ n : ℕ, ∀ B : I₂, (B 0 1).natAbs = n →
      ∃ P : I₂, IsUnit P.det ∧ (P*B) 0 1 = 0 from h _ A rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro B he
    by_cases hb : B 0 1 = 0
    · exact ⟨1,by simp,by simpa⟩
    obtain ⟨q,hq⟩ := mod_reduce hb (B 1 1)
    have hlt : (((W*L q)*B) 0 1).natAbs < n := by
      rw [← he]
      simpa [W,L,Matrix.mul_apply,Fin.sum_univ_two,add_comm] using hq
    obtain ⟨P,hp,h⟩ := ih _ hlt _ rfl
    exact ⟨P*(W*L q), int_mul_unit hp (int_mul_unit W_unit (L_unit _)),
      by rw [mul_assoc]; exact h⟩

theorem lower_mul (hA : A 0 1 = 0) (hB : B 0 1 = 0) : (A*B) 0 1 = 0 := by
  simp [Matrix.mul_apply, Fin.sum_univ_two, hA, hB]

theorem lower_cancel (hd : B.det ≠ 0) (hb : B 0 1 = 0) (h : (A*B) 0 1 = 0) :
    A 0 1 = 0 := by
  have h₁ : B 1 1 ≠ 0 := by
    intro he
    exact hd (by simp [det_fin_two, hb, he])
  simpa [Matrix.mul_apply, Fin.sum_univ_two, hb, h₁] using h

theorem center_dvd (hB : IsUnit B.det) (h : (B*A) 0 1 = 0) :
    B⁻¹ 0 1 ∣ A 0 1 := by
  refine ⟨(B*A) 1 1, ?_⟩
  have p : B⁻¹ * (B*A) = A := by rw [← mul_assoc, Matrix.nonsing_inv_mul B hB, one_mul]
  calc A 0 1 = (B⁻¹ * (B*A)) 0 1 := by rw [p]
       _ = B⁻¹ 0 1 * (B*A) 1 1 := by
           rw [Matrix.mul_apply,Fin.sum_univ_two,h,mul_zero,zero_add]

def Carries (S : Set F) (s : F) (M : R₂) (A : I₂) (V : I₂) : Prop :=
  ∀ U : I₂, IsUnit U.det → (U*A*V) 0 1 = 0 →
    Gen S (inside s (liftZ U * M * liftZ V))

def Fits (S : Set F) (s : F) (M : R₂) (A : I₂) : Prop :=
  ∀ V : I₂, IsUnit V.det → Carries S s M A V

structure Low (S : Set F) (s : F) : Prop where
  nz : s ≠ 0
  units : ∀ x ∈ S, x ≠ 0
  basic : 1 + s ∈ S

theorem FirstLevel.low (h : FirstLevel S s) : Low S s := ⟨h.nz,h.units,h.basic⟩

theorem Low.tri (hs : Low S s) (hA : IsUnit A.det) (h : A 0 1 = 0) :
    Gen S (inside s (liftZ A)) :=
  lower_inside hs.nz hs.basic (hs.units _ hs.basic) hA h

theorem Fits.mono {T : Set F} (g : Fits S s M A) (st : S ⊆ T) : Fits T s M A :=
  fun V hV U hU h => gen_mono st (g V hV U hU h)

theorem Fits.fixed (hs : Low S s) (hA : IsUnit A.det) : Fits S s (liftZ A) A := by
  intro V hV U hU h
  rw [← lift_mul, ← lift_mul]
  exact hs.tri (int_mul_unit (int_mul_unit hU hA) hV) h

theorem Fits.mul (hs : s ≠ 0) (hM : Fits S s M A) (hN : Fits S s N B)
    (hb : B.det ≠ 0) : Fits S s (M*N) (A*B) := by
  intro V hV U hU h
  obtain ⟨P,hP,h₀⟩ := center (B*V)
  rw [← mul_assoc] at h₀
  have h₁ : (U*A*P⁻¹) 0 1 = 0 := by
    have hdet : (P*B*V).det ≠ 0 := by
      rw [det_mul,det_mul]
      exact mul_ne_zero (mul_ne_zero hP.ne_zero hb) hV.ne_zero
    apply lower_cancel hdet h₀
    simp only [mul_assoc]
    rw [← mul_assoc P⁻¹ P, Matrix.nonsing_inv_mul P hP, one_mul]
    simpa only [mul_assoc] using h
  have t := (hM P⁻¹ (int_inv_unit hP) U hU h₁).mul (hN V hV P hP h₀)
  rw [← inside_mul hs] at t
  simp only [mul_assoc] at t ⊢
  rw [← mul_assoc (liftZ P⁻¹) (liftZ P), lift_left hP, one_mul] at t
  exact t

theorem Fits.baseline (hs : Low S s)
    (h : ∀ U : I₂, IsUnit U.det → acts S s U M) : Fits S s M 1 := by
  intro V hV U hU h₀
  rw [mul_one] at h₀
  have t := Gen.mul (h U hU) (hs.tri (int_mul_unit hU hV) h₀)
  rw [← inside_mul hs.nz, frame, lift_mul] at t
  simp only [mul_assoc] at t ⊢
  rw [← mul_assoc (liftZ U⁻¹) (liftZ U), lift_left hU, one_mul] at t
  exact t

theorem Fits.positive (f : FirstLevel S s) {x : F} (h : x ∈ S) :
    Fits S s (diag₁ x) (d₁ 1) := by
  rw [one_d₁]
  exact Fits.baseline f.low (fun U hU => (first_all f U hU).scale _ h)

theorem Fits.negative (f : FirstLevel S s) {x : F} (h : x ∈ S) :
    Fits S s (diag₁ x⁻¹) (d₂ 1) := by
  have e : d₂ 1 = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [d₂]
  rw [e]
  exact Fits.baseline f.low (fun U hU => acts_flip f.nz f.units hU
    ((first_all f U hU).scale _ h) (diag₁_right (f.units _ h)))

theorem shift {K J : I₂} {k l : R₂} {V R : I₂}
    (hs : Low S s) (ha : A.det ≠ 0) (hV : IsUnit V.det)
    (hk : Fits S s k K) (hl : Fits S s l J)
    (e : M*k = l*M) (ee : A*K = J*A)
    (hR : IsUnit R.det) (hr : (R*K*V) 0 1 = 0)
    (hc : Carries S s M A R⁻¹) : Carries S s M A V := by
  intro U hU h
  obtain ⟨T,hT,ht⟩ := center (A*R⁻¹)
  rw [← mul_assoc] at ht
  have hd : (U*A*V).det ≠ 0 := by
    rw [det_mul,det_mul]
    exact mul_ne_zero (mul_ne_zero hU.ne_zero ha) hV.ne_zero
  have hz : (T*J*U⁻¹) 0 1 = 0 := by
    apply lower_cancel hd h
    have z := lower_mul ht hr
    simp only [mul_assoc] at z ⊢
    rw [← mul_assoc R⁻¹ R, Matrix.nonsing_inv_mul R hR, one_mul,
      ← mul_assoc A K, ee, mul_assoc J] at z
    rw [← mul_assoc U⁻¹ U, Matrix.nonsing_inv_mul U hU, one_mul]
    exact z
  apply gen_left_cancel hs.units (hl U⁻¹ (int_inv_unit hU) T hT hz)
  have p := (hc T hT ht).mul (hk V hV R hR hr)
  rw [← inside_mul hs.nz] at p ⊢
  simp only [mul_assoc] at p ⊢
  rw [← mul_assoc (liftZ R⁻¹) (liftZ R), lift_left hR, one_mul,
    ← mul_assoc M k, e, mul_assoc l] at p
  rw [← mul_assoc (liftZ U⁻¹) (liftZ U), lift_left hU, one_mul]
  exact p

end LaurentSteps.Farey
