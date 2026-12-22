import Mathlib

namespace ClosureInterpSquareZeroCounterexample

private abbrev A := ZMod 4
private abbrev R := TrivSqZeroExt A A

private def t : Bool → A
  | false => 0
  | true => 2

private def E (p : Bool) (u : R) : A := u.fst + t p * u.snd
private def z (p : Bool) : R := ⟨-t p, 1⟩
private def zd (p q : Bool) : A := E p (z q)
private def J (p : Bool) : ℕ → R → A
  | 0, u => E p u
  | 1, u => 2 * u.snd
  | _ + 2, _ => 0

private theorem two_sq : (2 : A) * 2 = 0 := by decide
private theorem two_ne : (2 : A) ≠ 0 := by decide
private theorem t_sq (p : Bool) : t p * t p = 0 := by cases p <;> decide
private theorem two_t (p : Bool) : (2 : A) * t p = 0 := by cases p <;> decide

private theorem two_not_unit : ¬ IsUnit (2 : A) := by
  intro h
  exact two_ne (h.mul_left_cancel (two_sq.trans (mul_zero _).symm))

private theorem self_nonunit (p : Bool) : ¬ IsUnit (zd p p) := by
  have e : zd p p = 0 := by
    change -t p + t p * 1 = 0
    simp
  rw [e]
  intro h
  exact (show (0 : A) ≠ 1 by decide) (isUnit_zero_iff.1 h)

private theorem other_assoc : Associated (zd true false) (2 : A) := by
  have e : zd true false = (2 : A) := by decide
  rw [e]

private theorem E_one (p : Bool) : E p (1 : R) = 1 := by simp [E]

private theorem E_mul (p : Bool) (u v : R) : E p (u * v) = E p u * E p v := by
  change u.fst * v.fst + t p * (u.fst * v.snd + u.snd * v.fst) =
    (u.fst + t p * u.snd) * (v.fst + t p * v.snd)
  have hh := t_sq p
  linear_combination (-(u.snd * v.snd)) * hh

private theorem J_one_mul (p : Bool) (u v : R) :
    J p 1 (u * v) = J p 0 u * J p 1 v + J p 1 u * J p 0 v := by
  change 2 * (u.fst * v.snd + u.snd * v.fst) =
    (u.fst + t p * u.snd) * (2 * v.snd) + (2 * u.snd) * (v.fst + t p * v.snd)
  have hh := two_t p
  linear_combination (-(2 * u.snd * v.snd)) * hh

private theorem J_one_pair_zero (p : Bool) (u v : R) : J p 1 u * J p 1 v = 0 := by
  change (2 * u.snd) * (2 * v.snd) = 0
  calc
    _ = ((2 : A) * 2) * (u.snd * v.snd) := by ring
    _ = 0 := by rw [two_sq, zero_mul]

private theorem J_large (p : Bool) (j : ℕ) (h : 2 ≤ j) (u : R) : J p j u = 0 := by
  rcases j with _ | _ | j
  · omega
  · omega
  · rfl

private theorem J_leibniz (p : Bool) (j : ℕ) (u v : R) :
    J p j (u * v) = ∑ q ∈ Finset.HasAntidiagonal.antidiagonal j, J p q.1 u * J p q.2 v := by
  rcases j with _ | _ | j
  · rw [Finset.Nat.antidiagonal_zero, Finset.sum_singleton]
    exact E_mul p u v
  · have one_antidiagonal : Finset.HasAntidiagonal.antidiagonal (1 : ℕ) =
        {(0,1), (1,0)} := by decide
    rw [one_antidiagonal, Finset.sum_insert (by decide), Finset.sum_singleton]
    exact J_one_mul p u v
  · change 0 = _
    symm
    apply Finset.sum_eq_zero
    rintro ⟨i,k⟩ hk
    have hh : i + k = j + 2 := Finset.HasAntidiagonal.mem_antidiagonal.mp hk
    by_cases hi : 2 ≤ i
    · rw [J_large p i hi, zero_mul]
    · by_cases hl : 2 ≤ k
      · rw [J_large p k hl, mul_zero]
      · have hi' : i = 1 := by omega
        have hk' : k = 1 := by omega
        subst i
        subst k
        exact J_one_pair_zero p u v

private theorem weight_zero (p : Bool) (j : ℕ) (hj : j ≠ 0) (u : R) :
    (2 : A)^j * J p j u = 0 := by
  rcases j with _ | _ | j
  · contradiction
  · change 2 * (2 * u.snd) = 0
    rw [← mul_assoc, two_sq, zero_mul]
  · simp [J]

private theorem J_shift (p : Bool) (j : ℕ) (u : R) :
    (2 : A) * J p j u = J p (j + 1) (z p * u) := by
  rcases j with _ | _ | j
  · change 2 * (u.fst + t p * u.snd) = 2 * ((-t p) * u.snd + 1 * u.fst)
    have hh := two_t p
    linear_combination (2 * u.snd) * hh
  · simpa only [pow_one, J] using weight_zero p 1 (by decide) u
  · simp [J]

private theorem e_difference (p q : Bool) (u : R) :
    E q (z p * TrivSqZeroExt.inl (M := A) u.snd) = E q u - E p u := by
  change (-t p) * u.snd + t q * ((-t p) * 0 + 1 * u.snd) =
    (u.fst + t q * u.snd) - (u.fst + t p * u.snd)
  ring

universe uab urp upp

private def liftE (p : ULift.{upp} Bool) (u : ULift.{urp} R) : ULift.{uab} A := ⟨E p.down u.down⟩
private def liftZ (p : ULift.{upp} Bool) : ULift.{urp} R := ⟨z p.down⟩
private def liftZD (p q : ULift.{upp} Bool) : ULift.{uab} A := ULift.up (zd p.down q.down)
private def liftJ (p : ULift.{upp} Bool) (j : ℕ) (u : ULift.{urp} R) : ULift.{uab} A := ⟨J p.down j u.down⟩

private theorem lift_a_nonunit : ¬ IsUnit (2 : ULift.{uab} A) := by
  intro h
  have hh := h.map (ULift.ringEquiv : ULift.{uab} A ≃+* A).toRingHom
  change IsUnit (2 : A) at hh
  exact two_not_unit hh

private theorem lift_self_nonunit (p : ULift.{upp} Bool) : ¬ IsUnit (liftZD p p : ULift.{uab} A) := by
  intro h
  have hh := h.map (ULift.ringEquiv : ULift.{uab} A ≃+* A).toRingHom
  change IsUnit (zd p.down p.down) at hh
  exact self_nonunit p.down hh

private theorem lift_other_assoc : Associated (liftZD (ULift.up true : ULift.{upp} Bool) (ULift.up false)) (2 : ULift.{uab} A) := by
  have h : liftZD (ULift.up true : ULift.{upp} Bool) (ULift.up false) = (2 : ULift.{uab} A) :=
    congrArg ULift.up (show zd true false = 2 by decide)
  rw [h]

private theorem lift_unit (p : ULift.{upp} Bool) : IsUnit (liftJ p 0 (1 : ULift.{urp} R)) := by
  have h : liftJ p 0 (1 : ULift.{urp} R) = 1 := congrArg ULift.up (E_one p.down)
  rw [h]
  exact isUnit_one

private theorem lift_mul (p : ULift.{upp} Bool) (u v : ULift.{urp} R) :
    liftJ p 0 (u * v) = liftJ p 0 u * liftJ p 0 v :=
  congrArg ULift.up (E_mul p.down u.down v.down)

private theorem lift_leibniz (p : ULift.{upp} Bool) (j : ℕ) (u v : ULift.{urp} R) :
    (liftJ p j (u * v) : ULift.{uab} A) = ∑ q ∈ Finset.HasAntidiagonal.antidiagonal j,
      liftJ p q.1 u * liftJ p q.2 v := by
  let e : A →+* ULift.{uab} A := ULift.ringEquiv.symm.toRingHom
  change e (J p.down j (u.down * v.down)) =
    ∑ q ∈ Finset.HasAntidiagonal.antidiagonal j, e (J p.down q.1 u.down) * e (J p.down q.2 v.down)
  rw [J_leibniz, map_sum]
  simp only [map_mul]

private theorem lift_shift (p : ULift.{upp} Bool) (j : ℕ) (u : ULift.{urp} R) :
    (2 : ULift.{uab} A) * liftJ p j u = liftJ p (j + 1) (liftZ p * u) :=
  congrArg ULift.up (J_shift p.down j u.down)

private theorem lift_weight_zero (p : ULift.{upp} Bool) (j : ℕ) (hj : j ≠ 0) (u : ULift.{urp} R) :
    (2 : ULift.{uab} A)^j * liftJ p j u = 0 :=
  congrArg ULift.up (weight_zero p.down j hj u.down)

private theorem lift_division {κ : Type*} (p : ULift.{upp} Bool) (N : Submodule (ULift.{uab} A) (κ → ULift.{uab} A))
    (s' : κ → ULift.{urp} R) (hp : (fun k => liftJ p 0 (s' k)) ∈ N) :
    ∃ r : κ → ULift.{urp} R, (∀ k, r k ∈ (Set.univ : Set (ULift.{urp} R))) ∧
      ∀ (q : ULift.{upp} Bool) (j : ℕ),
        ((fun k => (2 : ULift.{uab} A)^j * liftJ q j (liftZ p * r k)) ∈ N ↔
          (fun k => (2 : ULift.{uab} A)^j * liftJ q j (s' k)) ∈ N) := by
  let r : κ → ULift.{urp} R := fun k => ULift.up (TrivSqZeroExt.inl (M := A) (s' k).down.snd)
  refine ⟨r, fun _ => Set.mem_univ _, ?_⟩
  intro q j
  by_cases hj : j = 0
  · subst j
    simp only [pow_zero, one_mul]
    change (fun k => liftE p (s' k)) ∈ N at hp
    change (fun k => liftE q (liftZ p * r k)) ∈ N ↔ (fun k => liftE q (s' k)) ∈ N
    have he : (fun k => liftE q (liftZ p * r k)) =
        (fun k => liftE q (s' k)) - (fun k => liftE p (s' k)) :=
      funext fun k => congrArg ULift.up (e_difference p.down q.down (s' k).down)
    rw [he]
    constructor
    · intro h
      simpa only [sub_add_cancel] using N.add_mem h hp
    · intro h
      exact N.sub_mem h hp
  · have h₁ : (fun k => (2 : ULift.{uab} A)^j * liftJ q j (liftZ p * r k)) = 0 :=
      funext (fun k => lift_weight_zero q j hj (liftZ p * r k))
    have h₂ : (fun k => (2 : ULift.{uab} A)^j * liftJ q j (s' k)) = 0 :=
      funext (fun k => lift_weight_zero q j hj (s' k))
    rw [h₁, h₂]

private def constantSection {κ : Type*} (_ : κ) : ULift.{urp} R := ULift.up (TrivSqZeroExt.inr (R := A) 1)

private theorem lift_hM {κ : Type*} (v : κ → ULift.{uab} A) :
    ((2 : ULift.{uab} A)^2) • v ∈ (⊥ : Submodule (ULift.{uab} A) (κ → ULift.{uab} A)) := by
  have h : (2 : ULift.{uab} A)^2 = 0 :=
    congrArg ULift.up (show (2 : A)^2 = 0 by decide)
  rw [h, zero_smul]
  exact Submodule.zero_mem _

private theorem lift_small {κ : Type*} (j : ℕ) :
    (fun k : κ => (2 : ULift.{uab} A)^j * liftJ (ULift.up false : ULift.{upp} Bool) j (constantSection k : ULift.{urp} R)) ∈
      (⊥ : Submodule (ULift.{uab} A) (κ → ULift.{uab} A)) := by
  apply (Submodule.mem_bot _).2
  funext k
  by_cases hj : j = 0
  · subst j
    exact congrArg ULift.up (show (2 : A)^0 * E false (TrivSqZeroExt.inr (R := A) 1) = 0 by decide)
  · exact lift_weight_zero _ _ hj _

end ClosureInterpSquareZeroCounterexample

open ClosureInterpSquareZeroCounterexample in
theorem Conjectures.Cuts.Refute04af2e3533b8e0a25d2e9970 : ¬ (by
  classical
  exact
    ∀ {A : Type*} {R : Type*} [CommRing A] [CommRing R]
        {π : Type*} {ι : Type*} {κ : Type*} {Λ : Type*} [Fintype ι]
        (a : A) (M : Submodule A (κ → A))
        (zd : π → π → A) (zAt : π → R) (jet : π → ℕ → R → A)
        (sect : Λ → Set R) (θ2 θ3 : π → Λ) (sub1 add2 : Λ → π → Λ)
        (P : ι → π) (Q : π) (L : Λ) (s : κ → R)
        (m : ℕ) (l : ι → ℕ)
        (ha : ¬ IsUnit a)
        (hzd_self : ∀ p : π, ¬ IsUnit (zd p p))
        (hP : ∀ i j : ι, i ≠ j → Associated (zd (P i) (P j)) a)
        (hQ : ∀ i : ι, Associated (zd Q (P i)) a)
        (hleib : ∀ (p : π) (j : ℕ) (t u : R),
          jet p j (t * u) = ∑ q ∈ Finset.HasAntidiagonal.antidiagonal j, jet p q.1 t * jet p q.2 u)
        (hjet0 : ∀ (p : π) (t u : R), jet p 0 (t * u) = jet p 0 t * jet p 0 u)
        (hz : ∀ (p : π) (j : ℕ) (u : R), a * jet p j u = jet p (j + 1) (zAt p * u))
        (hassoc : ∀ (p T : π), Associated (zd p T) a → Associated (jet p 0 (zAt T)) a)
        (hdiv : ∀ (p : π) (N : Submodule A (κ → A)) (L' : Λ) (s' : κ → R),
          (∀ k, s' k ∈ sect L') → (∃ t ∈ sect L', IsUnit (jet p 0 t)) →
          (fun k => jet p 0 (s' k)) ∈ N →
          ∃ r : κ → R, (∀ k, r k ∈ sect (sub1 L' p)) ∧
            ∀ (q : π) (j : ℕ),
              ((fun k => a ^ j * jet q j (zAt p * r k)) ∈ N ↔
              (fun k => a ^ j * jet q j (s' k)) ∈ N))
        (hxy : ∀ T : π, ∃ x y : R, x ∈ sect (θ2 T) ∧ y ∈ sect (θ3 T) ∧
          ∀ p : π, ¬ IsUnit (zd p T) → IsUnit (jet p 0 x) ∧ IsUnit (jet p 0 y))
        (hmul2 : ∀ (L' : Λ) (T : π) (t x : R),
          t ∈ sect L' → x ∈ sect (θ2 T) → t * x ∈ sect (add2 L' T))
        (hmul3 : ∀ (L' : Λ) (T : π) (y : R) (s' : κ → R),
          y ∈ sect (θ3 T) → (∀ k, s' k ∈ sect (sub1 L' T)) →
          ∀ k, y * s' k ∈ sect (add2 L' T))
        (hL : ∀ i : ι, ∃ t ∈ sect L, IsUnit (jet (P i) 0 t))
        (hs : ∀ k, s k ∈ sect L)
        (hm : ∑ i, l i = m)
        (hM : ∀ v : κ → A, (a ^ m) • v ∈ M)
        (h : ∀ (i : ι) (j : ℕ), j < l i →
          (fun k => a ^ j * jet (P i) j (s k)) ∈ M),
      ∀ j : ℕ, (fun k => a ^ j * jet Q j (s k)) ∈ M) := by
  classical
  intro H
  have impossible :=
    @H (ULift A) (ULift R) inferInstance inferInstance (ULift Bool) PUnit PUnit PUnit inferInstance
      2 ⊥ liftZD liftZ liftJ
      (fun _ => Set.univ) (fun _ => PUnit.unit) (fun _ => PUnit.unit)
      (fun _ _ => PUnit.unit) (fun _ _ => PUnit.unit)
      (fun _ => ULift.up false) (ULift.up true) PUnit.unit constantSection 2 (fun _ => 2)
      lift_a_nonunit lift_self_nonunit
      (fun i j hij => (hij (Subsingleton.elim i j)).elim)
      (fun _ => lift_other_assoc)
      lift_leibniz lift_mul lift_shift
      (fun _ _ h => h)
      (fun p N _ s' _ _ hs' => lift_division p N s' hs')
      (fun _ => ⟨1, 1, Set.mem_univ _, Set.mem_univ _, fun p _ => ⟨lift_unit p,lift_unit p⟩⟩)
      (fun _ _ _ _ _ _ => Set.mem_univ _)
      (fun _ _ _ _ _ _ _ => Set.mem_univ _)
      (fun _ => ⟨1, Set.mem_univ _, lift_unit (ULift.up false)⟩)
      (fun _ => Set.mem_univ _)
      (by simp)
      lift_hM
      (fun _ j _ => lift_small j)
      0
  have q := congrFun ((Submodule.mem_bot _).mp impossible) PUnit.unit
  have hval : (2 : A)^0 * E true (TrivSqZeroExt.inr (R := A) 1) = (2 : A) := by decide
  exact two_ne (hval.symm.trans (congrArg ULift.down q))
