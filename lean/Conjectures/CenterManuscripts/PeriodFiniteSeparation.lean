import Mathlib

theorem Conjectures.CenterManuscripts.PeriodFiniteSeparation : (by
  classical
  exact ∀ (G : Type) [Group G] (d : ℕ) (ρ : G →* Matrix.GeneralLinearGroup (Fin d) ℤ), Function.Injective ρ → ∀ S : Finset G, 1 ∉ S → ∃ (F : Type) (_ : Group F) (_ : Finite F) (π : G →* F), Function.Surjective π ∧ ∀ s ∈ S, ∀ g : G, ∀ x : F, π (g*s*g⁻¹)*x ≠ x) := by
  classical
  intro G _ d ρ hρ S hS
  let T := S ×ˢ (Finset.univ : Finset (Fin d × Fin d))
  let v : G × Fin d × Fin d → ℤ := fun a => (ρ a.1).val a.2.1 a.2.2 - (ρ 1).val a.2.1 a.2.2
  let N := T.sup (fun a => (v a).natAbs) + 1
  haveI : NeZero N := ⟨Nat.succ_ne_zero _⟩
  let f := Int.castRingHom (ZMod N)
  let u := (Matrix.GeneralLinearGroup.map (n := Fin d) f).comp ρ
  let π := u.rangeRestrict
  refine ⟨u.range,inferInstance,inferInstance,π,u.rangeRestrict_surjective,?_⟩
  intro s hs g x h
  have he : π (g*s*g⁻¹) = 1 := mul_right_cancel (h.trans (one_mul x).symm)
  rw [map_mul, map_mul, map_inv] at he
  have hπ : π s = 1 := by
    have hh := congrArg (fun y => (π g)⁻¹ * y * π g) he
    simpa [mul_assoc] using hh
  have hu : u s = u 1 := by
    rw [map_one]
    exact congrArg (fun a : u.range => a.val) hπ
  apply hS
  have hh : s = 1 := by
    apply hρ
    apply Units.ext
    funext i j
    have e := congrArg (fun a : Matrix.GeneralLinearGroup (Fin d) (ZMod N) => a.val i j) hu
    have ez : ((v (s,i,j) : ℤ) : ZMod N) = 0 := by
      dsimp [v]
      rw [Int.cast_sub, sub_eq_zero]
      exact e
    have hdiv := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp ez
    apply sub_eq_zero.mp
    change v (s,i,j) = 0
    by_contra ha
    have hle := Int.natAbs_le_of_dvd_ne_zero hdiv ha
    rw [Int.natAbs_natCast] at hle
    have hb : (v (s,i,j)).natAbs < N := Nat.lt_succ_of_le
      (Finset.le_sup (f := fun a => (v a).natAbs)
        (show (s,i,j) ∈ T from Finset.mem_product.mpr ⟨hs,Finset.mem_univ _⟩))
    exact (Nat.not_le.mpr hb) hle
  exact hh ▸ hs
