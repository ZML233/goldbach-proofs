import Mathlib
import ResearchSupport.Defs

theorem Conjectures.Goldbach.Hpz47mJoint : by
  classical
  exact
    ∀ (n t : ℕ) (S : Finset ℕ)
        (A : ℕ → ((Fin n → ZMod 2) →ₗ[ZMod 2] (Fin t → ZMod 2))),
      2^(n-t*S.card) - 1 ≤
        (Finset.univ.filter (fun x : Fin n → ZMod 2 => x ≠ 0 ∧ ∀ i ∈ S, A i x = 0)).card := by
  classical
  intro n t S A
  let f : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin t × ↥S → ZMod 2) :=
    LinearMap.pi fun j : Fin t × ↥S => (LinearMap.proj j.1).comp (A j.2)
  have hfk (x : Fin n → ZMod 2) : x ∈ f.ker ↔ ∀ i ∈ S, A i x = 0 := by
    rw [LinearMap.mem_ker]
    constructor
    · intro hx i hi
      ext j
      have h := congrFun hx (j, ⟨i,hi⟩)
      exact h
    · intro hx
      ext j
      have h := congrFun (hx j.2 j.2.property) j.1
      exact h
  have hd := f.finrank_range_add_finrank_ker
  rw [Module.finrank_pi, Fintype.card_fin] at hd
  have hr := f.range.finrank_le
  rw [Module.finrank_pi, Fintype.card_prod, Fintype.card_fin, Fintype.card_coe] at hr
  have hk : n-t*S.card ≤ Module.finrank (ZMod 2) f.ker := by omega
  let K := Finset.univ.filter (fun x : Fin n → ZMod 2 => ∀ i ∈ S, A i x = 0)
  have hK : K.card = 2^Module.finrank (ZMod 2) f.ker := by
    let e : ↥f.ker ≃ ↥K :=
      { toFun := fun x => ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hfk x).1 x.property⟩⟩
        invFun := fun x => ⟨x, (hfk x).2 (Finset.mem_filter.mp x.property).2⟩
        left_inv := fun x => Subtype.ext rfl
        right_inv := fun x => Subtype.ext rfl }
    have he := Fintype.card_congr e
    rw [Fintype.card_coe, Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card] at he
    exact he.symm
  have hzero : (0 : Fin n → ZMod 2) ∈ K := by
    simp [K]
  have hset : (Finset.univ.filter (fun x : Fin n → ZMod 2 =>
      x ≠ 0 ∧ ∀ i ∈ S, A i x = 0)) = K.erase 0 := by
    ext x
    simp [K]
  rw [hset, Finset.card_erase_of_mem hzero, hK]
  exact Nat.sub_le_sub_right (Nat.pow_le_pow_right (by decide) hk) 1
