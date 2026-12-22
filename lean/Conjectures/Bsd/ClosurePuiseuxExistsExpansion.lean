import Mathlib

/- Repeatedly remove the constant term and divide by the regular parameter.
The first-order recursion proves multiplicativity at each coefficient. -/
open PowerSeries in
theorem Conjectures.Bsd.ClosurePuiseuxExistsExpansion : (by classical exact ∀ {k R : Type*} [CommRing k] [CommRing R] (i : k →+* R) (r : R →+* k) (hri : ∀ a, r (i a) = a) {t : R} (ht : IsLeftRegular t) (hr : ∀ x, r x = 0 ↔ t ∣ x), ∃ f : R →+* PowerSeries k, (∀ a, f (i a) = PowerSeries.C a) ∧ (∀ x, PowerSeries.constantCoeff (f x) = r x) ∧ f t = PowerSeries.X) := by
  intro k R _ _ i r ri t ht hr
  have existsTail (x : R) : ∃ y : R, x - i (r x) = t*y :=
    (hr _).mp (by rw [map_sub,ri,sub_self])
  choose d hd using existsTail
  have d0 : d 0 = 0 := ht (by simp [← hd])
  have dc (a : k) : d (i a) = 0 := ht (by simp [← hd,ri])
  have da (x y : R) : d (x+y) = d x + d y := by
    apply ht; dsimp only
    rw [mul_add,← hd,← hd,← hd,map_add,map_add]
    ring
  have ds (a : k) (x : R) : d (i a*x) = i a*d x := by
    apply ht; dsimp only
    rw [← hd,map_mul,ri,map_mul,mul_left_comm t,← hd]
    ring
  let F (x : R) := mk (fun n => r (d^[n] x))
  have cc (x) : constantCoeff (F x) = r x := constantCoeff_mk
  have next (x) (n : ℕ) : coeff (n+1) (F x) = coeff n (F (d x)) := by
    simp only [F,coeff_mk,Function.iterate_succ_apply]
  have zero : F 0 = 0 := by
    ext n
    simp [F, Function.iterate_fixed d0]
  have const (a) : F (i a) = C a := by
    ext n
    cases n with
    | zero => rw [coeff_zero_eq_constantCoeff, cc,ri,constantCoeff_C]
    | succ n => rw [next,dc,zero,map_zero,coeff_C];simp
  have add (x y) : F (x+y) = F x + F y := by
    ext n
    rw [map_add]
    induction n generalizing x y with
    | zero => simp only [coeff_zero_eq_constantCoeff,cc,map_add]
    | succ n ih => rw [next,da,next,next,ih]
  have unit : F 1 = 1 := by simpa using const 1
  have step (x) : F x = C (r x) + X * F (d x) := by
    ext n
    rw [map_add]
    cases n with
    | zero => simp [coeff_zero_eq_constantCoeff,cc]
    | succ n => rw [next,coeff_succ_X_mul,coeff_C];simp
  have scale (a : k) (x) (n : ℕ) : coeff n (F (i a*x)) = a * coeff n (F x) := by
    induction n generalizing x with
    | zero => simp only [coeff_zero_eq_constantCoeff,cc,map_mul,ri]
    | succ n ih => rw [next,ds,ih,next]
  have prod (x y) : F (x*y) = F x * F y := by
    ext n
    induction n generalizing x with
    | zero => simp only [coeff_zero_eq_constantCoeff,cc,map_mul]
    | succ n ih =>
      have dm : d (x*y) = d x*y + i (r x)*d y := by
        apply ht; dsimp only
        rw [mul_add,mul_left_comm t (i _),← mul_assoc t,← hd,← hd,← hd,map_mul,map_mul]
        ring
      rw [next,dm,add,map_add,scale,ih,step x,add_mul,mul_assoc X,map_add,
        coeff_C_mul,coeff_succ_X_mul,next,add_comm]
  let f : R →+* PowerSeries k := {
    toFun := F
    map_zero' := zero
    map_one' := unit
    map_add' := add
    map_mul' := prod }
  refine ⟨f,const,cc,?_⟩
  have rt := (hr t).mpr dvd_rfl
  have dt : d t = 1 := ht (by simp [← hd,rt])
  change F t = X
  rw [step,dt,unit,rt,map_zero,zero_add,mul_one]
