import Mathlib
import Conjectures.Bsd.ClosureSeedPlace
import Conjectures.Bsd.ClosurePlaceCpNormUnit

private lemma ultrametric_bounded {F : Type*} [NormedField F] [IsUltrametricDist F]
    {z : F} (hz : IsIntegral ℤ z) : ‖z‖ ≤ 1 := by
  let v : Valuation F NNReal := NormedField.toValued.v
  let O := v.valuationSubring
  have hi : IsIntegral O z := hz.tower_top
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp hi
  have hm : z ∈ v.valuationSubring := hy ▸ y.property
  exact NNReal.coe_le_coe.mpr ((v.mem_valuationSubring_iff z).mp hm)

private lemma ultrametric_image {K F : Type*} [Field K] [NormedField F] [IsUltrametricDist F]
    (v : K →+* F) {x : K} (hx : IsIntegral ℤ x) : ‖v x‖ ≤ 1 :=
  ultrametric_bounded (hx.map v.toIntAlgHom)

open Conjectures.Bsd.SeedPlace in
private lemma posLog_abs_cofinite {K : Type*} [Field K] [NumberField K] (u : K) :
    ({w : Place K | Real.posLog (w.abs u) ≠ 0} : Set (Place K)).Finite := by
  classical
  have huq : IsAlgebraic ℚ u := Algebra.IsAlgebraic.isAlgebraic u
  have huz : IsAlgebraic ℤ u := (IsFractionRing.isAlgebraic_iff ℤ ℚ K).2 huq
  obtain ⟨n, hn, hInt_n⟩ := huz.exists_integral_multiple
  have hInt : IsIntegral ℤ ((n : K) * u) := by
    simpa [zsmul_eq_mul] using hInt_n
  set N : ℕ := n.natAbs
  have hN0 : N ≠ 0 := Int.natAbs_ne_zero.mpr hn
  have hSp : ({p : Nat.Primes | p.val ≤ N} : Set Nat.Primes).Finite := by
    refine Set.Finite.of_finite_image (f := Subtype.val) ?_ Subtype.val_injective.injOn
    exact (Set.finite_le_nat N).subset (by rintro _ ⟨p, hp, rfl⟩; exact hp)
  have hSw : ((Set.range (Place.arch (K := K))) ∪
      (⋃ p ∈ ({p : Nat.Primes | p.val ≤ N} : Set Nat.Primes),
        Set.range (fun e : FinEmb K p => Place.fin ⟨p, e⟩))).Finite :=
    (Set.finite_range _).union (hSp.biUnion fun p _ => Set.finite_range _)
  refine hSw.subset ?_
  intro w hw
  rw [Set.mem_setOf_eq] at hw
  cases w with
  | arch σ =>
    exact Or.inl ⟨σ, rfl⟩
  | fin vf =>
    rcases vf with ⟨p, e⟩
    refine Or.inr (Set.mem_iUnion₂.mpr ⟨p, ?_, e, rfl⟩)
    show p.val ≤ N
    by_contra hnot_le
    apply hw
    have hndvdN : ¬ p.val ∣ N :=
      fun hdvd => hnot_le (Nat.le_of_dvd (Nat.pos_of_ne_zero hN0) hdvd)
    have hndvd_n : ¬ (p.val : ℤ) ∣ n :=
      fun hd => hndvdN (Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hd))
    have hn_unit : ‖(n : Cp p)‖ = 1 :=
      (Conjectures.Bsd.ClosurePlaceCpNormUnit (p := p) (x := n)).mpr hndvd_n
    have hprod_le : ‖e ((n : K) * u)‖ ≤ 1 := ultrametric_image e hInt
    rw [map_mul, map_intCast, norm_mul, hn_unit, one_mul] at hprod_le
    have habs : (Place.fin ⟨p, e⟩).abs u = ‖e u‖ := by simp [Place.abs]
    rw [habs]
    exact (Real.posLog_eq_zero_iff ‖e u‖).2
      (by rw [abs_of_nonneg (norm_nonneg _)]; exact hprod_le)

open Conjectures.Bsd.SeedPlace in
theorem Conjectures.Goldbach.BsdClosurePlaceHtMulLe : (by classical exact ∀ {K : Type*} [Field K] [NumberField K] (x y : K), Conjectures.Bsd.SeedPlace.ht (x * y) ≤ Conjectures.Bsd.SeedPlace.ht x + Conjectures.Bsd.SeedPlace.ht y) := by
  classical
  intro K _ _ x y
  unfold Conjectures.Bsd.SeedPlace.ht Conjectures.Bsd.SeedPlace.psum
  rw [← add_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have hx := posLog_abs_cofinite x
  have hy := posLog_abs_cofinite y
  have hxy := posLog_abs_cofinite (x * y)
  let S : Finset (Place K) := ((hx.union hy).union hxy).toFinset
  have hsupp_x : Function.support (fun v : Place K => Real.posLog (v.abs x)) ⊆ (S : Set (Place K)) := by
    intro v hv
    rw [Finset.mem_coe]
    exact ((hx.union hy).union hxy).mem_toFinset.mpr (Or.inl (Or.inl hv))
  have hsupp_y : Function.support (fun v : Place K => Real.posLog (v.abs y)) ⊆ (S : Set (Place K)) := by
    intro v hv
    rw [Finset.mem_coe]
    exact ((hx.union hy).union hxy).mem_toFinset.mpr (Or.inl (Or.inr hv))
  have hsupp_xy : Function.support (fun v : Place K => Real.posLog (v.abs (x * y))) ⊆ (S : Set (Place K)) := by
    intro v hv
    rw [Finset.mem_coe]
    exact ((hx.union hy).union hxy).mem_toFinset.mpr (Or.inr hv)
  rw [finsum_eq_sum_of_support_subset _ hsupp_xy,
    finsum_eq_sum_of_support_subset _ hsupp_x,
    finsum_eq_sum_of_support_subset _ hsupp_y,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun v _ => ?_
  rw [map_mul]
  exact Real.posLog_mul
