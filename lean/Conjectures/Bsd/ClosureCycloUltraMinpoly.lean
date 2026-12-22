import Mathlib

open Polynomial

private lemma cycloNormLe {L : Type*} [NormedField L] [IsUltrametricDist L]
    {m : ℕ} [NeZero m] {ζ μ : L} (hζ : IsPrimitiveRoot ζ m) (hμ : IsPrimitiveRoot μ m) :
    ‖1 - μ‖ ≤ ‖1 - ζ‖ := by
  have hn : ‖ζ‖ = 1 := by
    apply (pow_left_inj₀ (norm_nonneg ζ) zero_le_one (NeZero.ne m)).mp
    rw [← norm_pow, hζ.pow_eq_one, norm_one, one_pow]
  obtain ⟨i, _, rfl⟩ := hζ.eq_pow_of_pow_eq_one hμ.pow_eq_one
  rw [norm_sub_rev, norm_sub_rev (1 : L) ζ, ← geom_sum_mul, norm_mul]
  refine mul_le_of_le_one_left (norm_nonneg _) ?_
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one
  intro k _
  rw [norm_pow, hn, one_pow]

private lemma cycloNormFactor {L : Type*} [NormedField L] [IsUltrametricDist L]
    {m : ℕ} [NeZero m] [NeZero (m : L)] {ζ : L} (hζ : IsPrimitiveRoot ζ m)
    {g : L[X]} (hg : g.Monic) (hd : g ∣ cyclotomic m L) :
    ‖g.eval 1‖ = ‖1 - ζ‖ ^ g.natDegree := by
  classical
  have hs : (cyclotomic m L).Splits := by
    rw [cyclotomic_eq_prod_X_sub_primitiveRoots hζ]
    exact Splits.prod (fun _ _ => Splits.X_sub_C _)
  have hsg := hs.of_dvd (cyclotomic_ne_zero m L) hd
  rw [hsg.eval_eq_prod_roots_of_monic hg, Multiset.norm_prod_map, hsg.natDegree_eq_card_roots]
  have hmap : g.roots.map (fun x => ‖1 - x‖) = g.roots.map (fun _ => ‖1 - ζ‖) := by
    apply Multiset.map_congr rfl
    intro x hx
    have hroot : (cyclotomic m L).IsRoot x :=
      ((mem_roots hg.ne_zero).mp hx).dvd hd
    have hx' := isRoot_cyclotomic_iff.mp hroot
    exact le_antisymm (cycloNormLe hζ hx') (cycloNormLe hx' hζ)
  rw [hmap, Multiset.map_const', Multiset.prod_replicate]

theorem Conjectures.Bsd.ClosureCycloUltraMinpoly : (by classical exact ∀ {K L : Type*} [NormedField K] [NormedField L] [NormedAlgebra K L] [IsUltrametricDist L] (p n : ℕ) [Fact p.Prime] (ζ : L), IsPrimitiveRoot ζ (p ^ (n + 1)) → ‖(p : K)‖ = (p : ℝ)⁻¹ → (∀ x : K, x ≠ 0 → ∃ m : ℤ, ‖x‖ = (p : ℝ) ^ m) → minpoly K ζ = Polynomial.cyclotomic (p ^ (n + 1)) K) := by
  classical
  intro K L _ _ _ _ p n hp ζ hζ hpn hd
  have hp1 : 1 < (p : ℝ) := by exact_mod_cast hp.out.one_lt
  have hp0 : 0 < (p : ℝ) := by linarith
  have hpnL : ‖(p : L)‖ = (p : ℝ)⁻¹ := by
    rw [← map_natCast (algebraMap K L), norm_algebraMap', hpn]
  have hpnz : (p : L) ≠ 0 := norm_pos_iff.mp (hpnL.symm ▸ inv_pos.mpr hp0)
  let m := p ^ (n + 1)
  have hm : 0 < m := pow_pos hp.out.pos _
  have : NeZero m := ⟨hm.ne'⟩
  have : NeZero (m : L) := ⟨by unfold m; rw [Nat.cast_pow]; exact pow_ne_zero _ hpnz⟩
  have hz : aeval ζ (cyclotomic m K) = 0 := by
    rw [← eval_map_algebraMap, map_cyclotomic]
    exact hζ.isRoot_cyclotomic hm
  have hi : IsIntegral K ζ := ⟨_, cyclotomic.monic m K, hz⟩
  have hdv := minpoly.dvd K ζ hz
  have hmon := minpoly.monic hi
  symm
  apply eq_of_monic_of_dvd_of_natDegree_le hmon (cyclotomic.monic m K) hdv
  have hv := cycloNormFactor hζ (cyclotomic.monic m L) (dvd_refl _)
  rw [natDegree_cyclotomic] at hv
  have he : eval 1 (cyclotomic m L) = (p : L) := eval_one_cyclotomic_prime_pow n
  rw [he, hpnL] at hv
  have hmap := Polynomial.map_dvd (algebraMap K L) hdv
  rw [map_cyclotomic] at hmap
  have hw := cycloNormFactor hζ (hmon.map (algebraMap K L)) hmap
  have hev := Polynomial.eval_map_apply (p := minpoly K ζ) (algebraMap K L) 1
  rw [map_one] at hev
  rw [hev, norm_algebraMap', natDegree_map] at hw
  have hlt : ‖1 - ζ‖ < 1 := by
    by_contra! h
    exact (not_le.mpr (inv_lt_one_of_one_lt₀ hp1)) (hv.symm ▸ one_le_pow₀ h)
  have hpos : 0 < ‖1 - ζ‖ := by
    by_contra! hn
    have hzero := le_antisymm hn (norm_nonneg _)
    rw [hzero, zero_pow (Nat.totient_pos.mpr hm).ne'] at hv
    exact (inv_pos.mpr hp0).ne' hv
  have hne : eval 1 (minpoly K ζ) ≠ 0 :=
    norm_pos_iff.mp (hw.symm ▸ pow_pos hpos _)
  obtain ⟨j, hj⟩ := hd _ hne
  rw [hj] at hw
  have hjneg : j < 0 := by
    apply (zpow_right_strictMono₀ hp1).lt_iff_lt.mp
    rw [zpow_zero, hw]
    exact pow_lt_one₀ hpos.le hlt (minpoly.natDegree_pos hi).ne'
  have hjle := (zpow_right_strictMono₀ hp1).monotone (show j ≤ -1 from by omega)
  rw [zpow_neg_one, hw, hv] at hjle
  rw [natDegree_cyclotomic]
  exact (pow_right_strictAnti₀ hpos hlt).le_iff_ge.mp hjle
