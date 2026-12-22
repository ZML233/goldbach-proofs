import Mathlib.Data.Finsupp.WellFounded
import Mathlib.RingTheory.MvPowerSeries.Basic
open MvPowerSeries

theorem Conjectures.Bsd.ClosureExtRingHomOfCc : (by classical exact ∀ {σ τ R S : Type*} [CommRing R] [CommRing S] [Finite σ] (F G : MvPowerSeries σ R →+* MvPowerSeries τ S), (∀ r : R, F (MvPowerSeries.C r) = G (MvPowerSeries.C r)) → (∀ i : σ, F (MvPowerSeries.X i) = G (MvPowerSeries.X i)) → (∀ i : σ, MvPowerSeries.constantCoeff (G (MvPowerSeries.X i)) = 0) → F = G) := by
  classical
  intro σ τ R S _ _ _ F G hC hX hc
  let _ := Fintype.ofFinite σ
  apply RingHom.ext
  intro φ
  apply MvPowerSeries.ext
  intro n
  induction n using WellFoundedLT.induction generalizing φ with
  | ind n ih =>
    have var (i : σ) (g : MvPowerSeries σ R) :
        coeff n (F (X i * g)) = coeff n (G (X i * g)) := by
      rw [map_mul F,map_mul G,hX,coeff_mul,coeff_mul]
      apply Finset.sum_congr rfl
      intro p hp
      have he := Finset.mem_antidiagonal.mp hp
      by_cases hp0 : p.1 = 0
      · rw [hp0,coeff_zero_eq_constantCoeff_apply,hc,zero_mul,zero_mul]
      · have hlt : p.2 < n := by
          rw [← he]
          exact lt_add_of_pos_left _ (pos_iff_ne_zero.mpr hp0)
        rw [ih p.2 hlt g]
    have aux (s : Finset σ) (f : MvPowerSeries σ R)
        (h : ∀ m : σ →₀ ℕ, (∀ i ∈ s, m i = 0) → coeff m f = 0) :
        coeff n (F f) = coeff n (G f) := by
      induction s using Finset.induction_on generalizing f with
      | empty =>
        have hz : f = 0 := eq_zero_iff_forall_coeff_zero.mpr (fun m => h m (by simp))
        rw [hz,map_zero F,map_zero G]
      | @insert i s _ hs =>
        let g : MvPowerSeries σ R := fun m => if m i = 0 then coeff m f else 0
        have hg : ∀ m, coeff m g = if m i = 0 then coeff m f else 0 := fun _ => rfl
        have he : X i ∣ f - g := X_dvd_iff.mpr (by
          intro m hm
          rw [map_sub,hg,ite_eq_left hm,sub_self])
        obtain ⟨u,hu⟩ := he
        have hfg := hs g (by
          intro m hm
          rw [hg]
          split
          · rename_i hi
            apply h
            simpa using And.intro hi hm
          · rfl)
        rw [sub_eq_iff_eq_add.mp hu,map_add,map_add,map_add,map_add,var,hfg]
    have h := aux Finset.univ (φ - C (constantCoeff φ)) (by
      intro m hm
      have hm0 : m = 0 := Finsupp.ext fun i => hm i (Finset.mem_univ _)
      rw [hm0,map_sub,coeff_zero_C,coeff_zero_eq_constantCoeff_apply,sub_self])
    rw [map_sub,map_sub,hC,map_sub,map_sub] at h
    exact sub_left_inj.mp h
