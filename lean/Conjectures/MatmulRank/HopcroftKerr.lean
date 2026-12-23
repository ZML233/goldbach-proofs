import Mathlib

private def mmHK (p r : ℕ) : Prop :=
  ∃ (U : Fin r → Fin 2 → Fin 2 → ℤ) (V : Fin r → Fin 2 → Fin p → ℤ)
    (W : Fin r → Fin 2 → Fin p → ℤ),
    ∀ (i i' j j' : Fin 2) (k k' : Fin p),
      ∑ q : Fin r, U q i j * V q j' k * W q i' k' =
        if i = i' ∧ j = j' ∧ k = k' then 1 else 0

private theorem glueHK {p d r s : ℕ} (u : mmHK p r) (v : mmHK d s) :
    mmHK (p+d) (r+s) := by
  obtain ⟨A,B,C,H⟩ := u
  obtain ⟨A',B',C',H'⟩ := v
  let e : Fin r ⊕ Fin s ≃ Fin (r+s) := finSumFinEquiv
  let f : Fin p ⊕ Fin d ≃ Fin (p+d) := finSumFinEquiv
  let glue (X : Fin r → Fin 2 → Fin p → ℤ) (Y : Fin s → Fin 2 → Fin d → ℤ) :=
    fun (t : Fin (r+s)) (a : Fin 2) (k : Fin (p+d)) =>
      Sum.elim (fun q => Sum.elim (X q a) (fun _ => 0) (f.symm k))
        (fun q => Sum.elim (fun _ => 0) (Y q a) (f.symm k)) (e.symm t)
  refine ⟨fun t => Sum.elim A A' (e.symm t),glue B B',glue C C',?_⟩
  intro i l j h k g
  obtain ⟨b,rfl⟩ := f.surjective k
  obtain ⟨c,rfl⟩ := f.surjective g
  rw [← Equiv.sum_comp e, Fintype.sum_sum_type]
  cases b <;> cases c <;> simp [glue,H,H']

private theorem oneHK : mmHK 1 4 := by
  refine ⟨![!![1,0;0,0],!![0,1;0,0],!![0,0;1,0],!![0,0;0,1]],
          ![!![1;0],!![0;1],!![1;0],!![0;1]],
          ![!![1;0],!![1;0],!![0;1],!![0;1]],?_⟩
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
  decide +kernel

private theorem twoHK : mmHK 2 7 := by
  refine ⟨![!![1,0;0,1],!![0,0;1,1],!![1,0;0,0],!![0,0;0,1],
            !![1,1;0,0],!![-1,0;1,0],!![0,1;0,-1]],
          ![!![1,0;0,1],!![1,0;0,0],!![0,1;0,-1],!![-1,0;1,0],
            !![0,0;0,1],!![1,1;0,0],!![0,0;1,1]],
          ![!![1,0;0,1],!![0,0;1,-1],!![0,1;0,1],!![1,0;1,0],
            !![-1,1;0,0],!![0,0;0,1],!![1,0;0,0]],?_⟩
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
  decide +kernel

private theorem allHK (p : ℕ) : mmHK p ((7*p+1)/2) := by
  induction p using Nat.strong_induction_on with
  | ind p ih =>
    match p with
    | 0 =>
      refine ⟨fun t => Fin.elim0 t,fun t => Fin.elim0 t,fun t => Fin.elim0 t,?_⟩
      intro i l j h k
      exact Fin.elim0 k
    | 1 => exact oneHK
    | p+2 =>
      rw [show (7*(p+2)+1)/2 = (7*p+1)/2 + 7 by omega]
      exact glueHK (ih p (by omega)) twoHK

theorem Conjectures.MatmulRank.HopcroftKerr : (by
  exact
    let MM : (R : Type) → [CommRing R] → ℕ → ℕ → ℕ → ℕ → Prop :=
      fun R _ n m p r => ∃ (U : Fin r → Fin n → Fin m → R) (V : Fin r → Fin m → Fin p → R) (W : Fin r → Fin n → Fin p → R),
        ∀ (i i' : Fin n) (j j' : Fin m) (k k' : Fin p),
          ∑ q : Fin r, U q i j * V q j' k * W q i' k' = if i = i' ∧ j = j' ∧ k = k' then 1 else 0
    ∀ p : ℕ, MM ℤ 2 2 p ((7 * p + 1) / 2)) := by
  exact allHK
