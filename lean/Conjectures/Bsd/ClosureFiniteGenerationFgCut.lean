import Mathlib

theorem Conjectures.Bsd.ClosureFiniteGenerationFgCut : (
by classical exact ∀ {M : Type*} [CommMonoid M] (w : M →* Multiplicative ℤ) {P : Submonoid M} (hP : P.FG), ∃ S : Finset M, (Submonoid.closure (S : Set M) : Set M) = {x | x ∈ P ∧ 0 ≤ Multiplicative.toAdd (w x)}
) := by
  intro M _ w P hP
  obtain ⟨s, rfl⟩ := Submonoid.isMulFG_iff.mp hP
  haveI : WellQuasiOrderedLE (Multiplicative (Option s → ℕ)) :=
    ⟨(wellQuasiOrdered_le : @WellQuasiOrdered (Option s → ℕ) (· ≤ ·))⟩
  let eval : Multiplicative (Option s → ℕ) →* M :=
    { toFun := fun x => ∏ a : s, (a : M) ^ (Multiplicative.toAdd x (some a))
      map_one' := by simp
      map_mul' := by
        intro x y
        simp only [toAdd_mul, Pi.add_apply, pow_add]
        exact Finset.prod_mul_distrib }
  let balance : Multiplicative (Option s → ℕ) →* Multiplicative ℤ :=
    { toFun := fun x => Multiplicative.ofAdd ((Multiplicative.toAdd x none : ℕ) : ℤ)
      map_one' := by simp
      map_mul' := by
        intro x y
        simp only [toAdd_mul, Pi.add_apply, Nat.cast_add, ofAdd_add] }
  obtain ⟨S, hS⟩ := Submonoid.isMulFG_iff.mp
    ((Submonoid.fg_eqLocusM (w.comp eval) balance).map eval)
  refine ⟨S, ?_⟩
  rw [hS]
  ext x
  constructor
  · rintro ⟨v, hv, rfl⟩
    have hv' : w (eval v) = balance v := hv
    constructor
    · exact Submonoid.prod_mem _ (fun i _ =>
        Submonoid.pow_mem _ (Submonoid.subset_closure (Finset.mem_coe.2 i.2)) _)
    · show (0 : ℤ) ≤ Multiplicative.toAdd (w (eval v))
      rw [hv']
      exact Int.natCast_nonneg _
  · rintro ⟨hx, hw⟩
    obtain ⟨a, rfl⟩ := Submonoid.mem_closure_finset'.1 hx
    refine ⟨Multiplicative.ofAdd (fun o => Option.elim o
      (Multiplicative.toAdd (w (∏ i : s, i.1 ^ a i))).toNat a), ?_, rfl⟩
    show w (∏ i : s, i.1 ^ a i) = Multiplicative.ofAdd
      (((Multiplicative.toAdd (w (∏ i : s, i.1 ^ a i))).toNat : ℕ) : ℤ)
    rw [Int.toNat_of_nonneg hw]
    rfl
