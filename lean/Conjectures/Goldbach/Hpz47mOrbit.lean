import Mathlib

open Finset


theorem Conjectures.Goldbach.Hpz47mOrbit : (by
  classical
  exact
    ∀ (n : ℕ) (J : Finset (Fin n)) (x : Fin n → ZMod 2)
        (G : Finset ((Fin n → ZMod 2) ≃ₗ[ZMod 2] (Fin n → ZMod 2))),
      x ≠ 0 → (∀ g, g ∈ G) →
      (G.filter (fun g => ∀ j ∈ J, g x j = 0)).card * (2^n - 1) =
        G.card * (2^(n-J.card) - 1)) := by
  classical
  intro n J x G hx hG
  let V := Fin n → ZMod 2
  let U := (univ : Finset V).erase 0
  let Z := (univ : Finset V).filter (fun y => ∀ j ∈ J, y j = 0)
  let C := fun y : V => G.filter (fun g => ∀ j ∈ J, g y j = 0)
  have hu : U.card = 2^n - 1 := by
    simp [U, V, card_erase_of_mem, ZMod.card]
  have hz : Z.card = 2^(n-J.card) := by
    have ht : Z.card = (univ : Finset (↥(Jᶜ) → ZMod 2)).card := by
      apply card_bij (fun y _ (j : ↥(Jᶜ)) => y j.val)
      · exact fun _ _ => mem_univ _
      · intro y hy z hz' he
        funext j
        by_cases hj : j ∈ J
        · exact ((mem_filter.mp hy).2 j hj).trans ((mem_filter.mp hz').2 j hj).symm
        · exact congrFun he ⟨j,mem_compl.mpr hj⟩
      · intro z _
        refine ⟨fun j => if hj : j ∈ Jᶜ then z ⟨j,hj⟩ else 0,
          mem_filter.mpr ⟨mem_univ _,?_⟩,?_⟩
        · intro j hj
          simp [hj]
        · funext j
          simp [j.property]
    rw [ht]
    simp [ZMod.card]
  have same (y : V) (hy : y ∈ U) : (C y).card = (C x).card := by
    have hny : y ≠ 0 := (mem_erase.mp hy).1
    let f := LinearEquiv.toSpanNonzeroSingleton (ZMod 2) V x hx
    let g := LinearEquiv.toSpanNonzeroSingleton (ZMod 2) V y hny
    obtain ⟨e,he⟩ := Submodule.exists_linearEquiv_restrict_eq (f.symm.trans g)
    have hxy : e x = y := by
      have h := he (f 1)
      rw [LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply] at h
      simpa [f,g] using h.symm
    apply card_bij (fun p _ => e.trans p)
    · intro p hp
      refine mem_filter.mpr ⟨hG _,?_⟩
      simpa only [LinearEquiv.trans_apply,hxy] using (mem_filter.mp hp).2
    · intro p _ q _ hpq
      ext z j
      have := DFunLike.congr_fun hpq (e.symm z)
      simpa using congrFun this j
    · intro p hp
      refine ⟨e.symm.trans p,mem_filter.mpr ⟨hG _,?_⟩,?_⟩
      · rw [← hxy]
        simpa using (mem_filter.mp hp).2
      · ext z j
        simp
  have good (g : V ≃ₗ[ZMod 2] V) :
      (U.filter (fun y => ∀ j ∈ J, g y j = 0)).card = 2^(n-J.card)-1 := by
    have h0 : (0 : V) ∈ Z := mem_filter.mpr ⟨mem_univ _,fun _ _ => rfl⟩
    rw [← hz,← card_erase_of_mem h0]
    apply card_bij (fun y _ => g y)
    · intro y hy
      obtain ⟨ha,hb⟩ := mem_filter.mp hy
      exact mem_erase.mpr ⟨(map_ne_zero_iff g g.injective).mpr (mem_erase.mp ha).1,
        mem_filter.mpr ⟨mem_univ _,hb⟩⟩
    · exact fun _ _ _ _ h => g.injective h
    · intro z h
      obtain ⟨hn,hm⟩ := mem_erase.mp h
      refine ⟨g.symm z,mem_filter.mpr ⟨mem_erase.mpr ⟨?_,mem_univ _⟩,?_⟩,
        g.apply_symm_apply _⟩
      · exact (map_ne_zero_iff g.symm g.symm.injective).mpr hn
      · simpa using (mem_filter.mp hm).2
  change (C x).card * _ = _
  calc
    _ = ∑ _y ∈ U, (C x).card := by rw [sum_const,smul_eq_mul,hu,mul_comm]
    _ = ∑ y ∈ U, (C y).card := sum_congr rfl (fun y hy => (same y hy).symm)
    _ = ∑ g ∈ G, (U.filter (fun y => ∀ j ∈ J, g y j = 0)).card := by
      simp only [C,card_filter]
      rw [sum_comm]
    _ = ∑ _g ∈ G, (2^(n-J.card)-1 : ℕ) := sum_congr rfl (fun g _ => good g)
    _ = _ := by rw [sum_const,smul_eq_mul]
