import Mathlib
import Conjectures.Bsd.ClosureX02LocalCftCyclic

theorem Conjectures.M08.orbit45 : (by classical exact ∀ {K L : Type} [NontriviallyNormedField K] [NontriviallyNormedField L] [NormedAlgebra K L] [FiniteDimensional K L] [IsGalois K L] [IsCyclic Gal(L/K)] [ProperSpace L] [CompleteSpace K] (hu : ∀ x y : K, ‖x+y‖ ≤ max ‖x‖ ‖y‖) (f : L → Lˣ) (r : ℝ) (hr : 0 < r) (hf : ∀ x y, ‖x‖ < r → ‖y‖ < r → f (x+y) = f x * f y) (hi : Set.InjOn f (Metric.ball 0 r)) (ho : ∀ t > 0, f '' Metric.ball 0 t ∈ nhds 1) (hn : ∀ x, ‖x‖ < r → ‖(f x : L)‖ = 1) (he : ∀ (g : Gal(L/K)) x, ‖x‖ < r → g (f x) = (f (g x) : L)), ∃ (A : AddSubgroup K) (R : (Gal(L/K) → A) →+ Additive Lˣ), Function.Injective R ∧ Set.range (fun x => Additive.toMul (R x)) ∈ nhds 1 ∧ (∀ x, ‖(Additive.toMul (R x) : Lˣ).val‖ = 1) ∧ ∀ g x, Additive.toMul (R (fun h => x (g⁻¹ * h))) = g • Additive.toMul (R x)) := by
  classical
  intro K L _ _ _ _ _ _ _ _ hu f r hr hf hi ho hn he
  let B := IsGalois.normalBasis K L
  let E : (Gal(L/K) → K) ≃L[K] L := B.equivFun.symm.toContinuousLinearEquiv
  have eqv (g : Gal(L/K)) (v : Gal(L/K) → K) :
      E (fun s => v (g⁻¹ * s)) = g (E v) := by
    change B.equivFun.symm _ = g (B.equivFun.symm v)
    rw [Module.Basis.equivFun_symm_apply, Module.Basis.equivFun_symm_apply, map_sum]
    refine Fintype.sum_equiv (Equiv.mulLeft g⁻¹) _ _ fun s => ?_
    rw [map_smul]
    change v (g⁻¹ * s) • B s = v (g⁻¹ * s) • g (B (g⁻¹ * s))
    have eq : g (B (g⁻¹ * s)) = B s := by
      unfold B
      rw [IsGalois.normalBasis_apply (g⁻¹ * s), IsGalois.normalBasis_apply s,
        ← AlgEquiv.mul_apply, mul_inv_cancel_left]
    rw [eq]
  obtain ⟨d, hd, hsmall⟩ := Metric.mem_nhds_iff.mp
    (E.continuous.continuousAt (x := 0) |>.preimage_mem_nhds
      (show Metric.ball (0 : L) r ∈ nhds (E 0) by rw [map_zero]; exact Metric.ball_mem_nhds _ hr))
  let A : AddSubgroup K :=
    ⟨⟨⟨{a | ‖a‖ < d}, fun {a b} ha hb => (hu a b).trans_lt (max_lt ha hb)⟩,
      by change ‖(0 : K)‖ < d; rwa [norm_zero]⟩,
      fun {a} ha => by change ‖-a‖ < d; rw [norm_neg]; exact ha⟩
  let liftA (x : Gal(L/K) → A) : Gal(L/K) → K := fun g => (x g).val
  have hs (x) : E (liftA x) ∈ Metric.ball 0 r :=
    hsmall (mem_ball_zero_iff.mpr ((pi_norm_lt_iff hd).mpr (fun i => (x i).property)))
  let R : (Gal(L/K) → A) →+ Additive Lˣ := AddMonoidHom.mk'
    (fun x => Additive.ofMul (f (E (liftA x)))) (by
      intro x y
      have hxy : liftA (x+y) = liftA x + liftA y := rfl
      rw [hxy,map_add,hf _ _ (mem_ball_zero_iff.mp (hs x)) (mem_ball_zero_iff.mp (hs y))]
      rfl)
  refine ⟨A,R,?_,?_,?_,?_⟩
  · intro x y h
    have heq : f (E (liftA x)) = f (E (liftA y)) := congrArg Additive.toMul h
    have hl := E.injective (hi (hs x) (hs y) heq)
    exact funext fun i => Subtype.ext (congrFun hl i)
  · obtain ⟨t, ht, hsub⟩ := Metric.mem_nhds_iff.mp
      (E.symm.continuous.continuousAt (x := 0) |>.preimage_mem_nhds
        (show Metric.ball (0 : Gal(L/K) → K) d ∈ nhds (E.symm 0) by
          rw [map_zero]; exact Metric.ball_mem_nhds _ hd))
    refine Filter.mem_of_superset (ho t ht) ?_
    rintro _ ⟨u,hu',rfl⟩
    have hc : ‖E.symm u‖ < d := mem_ball_zero_iff.mp (hsub hu')
    let x : Gal(L/K) → A := fun i => ⟨E.symm u i, (pi_norm_lt_iff hd).mp hc i⟩
    refine ⟨x,?_⟩
    change f (E (E.symm u)) = f u
    rw [E.apply_symm_apply]
  · exact fun x => hn _ (mem_ball_zero_iff.mp (hs x))
  · intro g x
    apply Units.ext
    change (f (E (fun s => liftA x (g⁻¹ * s))) : L) = g (f (E (liftA x)) : L)
    rw [eqv,he g _ (mem_ball_zero_iff.mp (hs x))]

theorem Conjectures.M08.compact45 {L : Type} [NontriviallyNormedField L] [ProperSpace L]
    {P : Subgroup Lˣ} (hp : (P : Set Lˣ) ∈ nhds 1) (x : Lˣ)
    (mem : x ∈ P) (hx : 1 < ‖x.val‖) : P.index ≠ 0 := by
  let A : Set L := Metric.closedBall (0 : L) ‖x.val‖ ∩ {u | 1 ≤ ‖u‖}
  have hA : IsCompact A := (isCompact_closedBall _ _).inter_right
    (isClosed_le continuous_const continuous_norm)
  let : CompactSpace A := isCompact_iff_compactSpace.mp hA
  have nz (u : A) : (u : L) ≠ 0 :=
    norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one u.property.2)
  let lift (u : A) : Lˣ := Units.mk0 u.val (nz u)
  have hc : Continuous lift := by
    apply Units.continuous_iff.mpr
    exact ⟨continuous_subtype_val, continuous_subtype_val.inv₀ nz⟩
  let q : A → Lˣ ⧸ P := fun u => QuotientGroup.mk (lift u)
  have cq : Continuous q := QuotientGroup.continuous_mk.comp hc
  have onto : Function.Surjective q := by
    intro v
    obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective P v
    obtain ⟨n, hmin, hmax⟩ := exists_mem_Ico_zpow (norm_pos_iff.mpr y.ne_zero) hx
    have hpos : 0 < ‖x.val‖ := zero_lt_one.trans hx
    have hn : 0 < ‖x.val‖ ^ n := zpow_pos hpos _
    let u := y / x ^ n
    have calcNorm : ‖u.val‖ = ‖y.val‖ / ‖x.val‖ ^ n := by
      rw [show u = y / x ^ n from rfl, Units.val_div_eq_div_val,
        Units.val_zpow_eq_zpow_val, norm_div, norm_zpow]
    have hu : u.val ∈ A := by
      constructor
      · rw [Metric.mem_closedBall, dist_zero_right, calcNorm, div_le_iff₀ hn, mul_comm]
        rw [zpow_add_one₀ hpos.ne'] at hmax
        exact hmax.le
      · change (1 : ℝ) ≤ ‖u.val‖
        rw [calcNorm, one_le_div hn]
        exact hmin
    refine ⟨⟨u.val,hu⟩, ?_⟩
    have elu : lift ⟨u.val,hu⟩ = u := Units.ext rfl
    change QuotientGroup.mk (lift ⟨u.val,hu⟩) = QuotientGroup.mk y
    rw [elu, QuotientGroup.eq]
    have eq : u⁻¹ * y = x ^ n := by rw [inv_mul_eq_iff_eq_mul]; exact (div_mul_cancel y (x^n)).symm
    rw [eq]
    exact P.zpow_mem mem n
  let : DiscreteTopology (Lˣ ⧸ P) :=
    QuotientGroup.discreteTopology_iff.mpr (P.isOpen_of_mem_nhds hp)
  have hfin := (isCompact_range cq).finite_of_discrete
  rw [Set.range_eq_univ.mpr onto, Set.finite_univ_iff] at hfin
  rw [P.index_eq_card]
  exact Nat.card_pos.ne'

-- We use the regular-module index criterion from ClosureX02LocalCftCyclic.
open OAI.NumberTheory.RankCircuits.LT.CFT.Local Additive

theorem Conjectures.Bsd.ClosureCftNonarchIndex : (by classical exact ∀ {K L : Type} [NontriviallyNormedField K] [NontriviallyNormedField L] [NormedAlgebra K L] [FiniteDimensional K L] [IsGalois K L] [IsCyclic Gal(L/K)] [ProperSpace L] [CompleteSpace K] (hu : ∀ x y : K, ‖x+y‖ ≤ max ‖x‖ ‖y‖) (f : L → Lˣ) (r : ℝ) (hr : 0 < r) (hf : ∀ x y, ‖x‖ < r → ‖y‖ < r → f (x+y) = f x * f y) (hi : Set.InjOn f (Metric.ball 0 r)) (ho : ∀ t > 0, f '' Metric.ball 0 t ∈ nhds 1) (hn : ∀ x, ‖x‖ < r → ‖(f x : L)‖ = 1) (he : ∀ (g : Gal(L/K)) x, ‖x‖ < r → g (f x) = (f (g x) : L)), (Units.map (Algebra.norm K (S := L))).range.index = Module.finrank K L) := by
  classical
  intro K L _ _ _ _ _ _ _ _ hu f r hr hf hi ho hn he
  obtain ⟨A, R, hinj, hnb, hunit, hact⟩ :=
    Conjectures.M08.orbit45 (K := K) (L := L) hu f r hr hf hi ho hn he
  obtain ⟨σ, hs⟩ := isCyclic_iff_exists_zpowers_eq_top.mp (inferInstance : IsCyclic Gal(L/K))
  have gen (g : Gal(L/K)) : g ∈ Subgroup.zpowers σ := hs.symm ▸ Subgroup.mem_top g
  let incl := Units.map (algebraMap K L).toMonoidHom
  have inj : Function.Injective incl := by
    intro a b e
    exact Units.ext ((algebraMap K L).injective (congrArg Units.val e))
  let δ := MonoidHom.id _ / Units.map (σ : L →* L)
  let T := incl.comp (Units.map (Algebra.norm K (S := L)))
  have fixed (a : Kˣ) : δ (incl a) = 1 := by
    change incl a / (σ • incl a) = 1
    exact div_eq_one.mpr (Units.ext (σ.commutes a.val).symm)
  have invariant : δ.ker = incl.range := by
    refine le_antisymm (fun u h => ?_) ?_
    · have e : σ • u = u := (div_eq_one.mp (show u / (σ • u) = 1 from h)).symm
      have all (g : Gal(L/K)) : g u.val = u.val :=
        congrArg Units.val (smul_eq_self_of_mem_zpowers (gen g) e)
      obtain ⟨a, ha⟩ := (IsGalois.mem_range_algebraMap_iff_fixed u.val).mpr all
      have h0 : a ≠ 0 := by
        intro z
        exact u.ne_zero (by rw [← ha, z, map_zero])
      exact ⟨Units.mk0 a h0, Units.ext ha⟩
    · rintro _ ⟨a, rfl⟩
      exact fixed a
  have exactness : T.ker = δ.range := by
    apply le_antisymm
    · intro u h
      have zero : Algebra.norm K u.val = 1 :=
        congrArg Units.val (inj ((T.mem_ker.mp h).trans (map_one incl).symm))
      obtain ⟨v, hv⟩ := groupCohomology.exists_div_of_norm_eq_one gen zero
      exact ⟨v, Units.ext ((Units.val_div_eq_div_val v (σ • v)).trans hv)⟩
    · rintro _ ⟨v, rfl⟩
      rw [T.mem_ker, MonoidHom.comp_apply, map_eq_one_iff _ inj]
      change Units.map (Algebra.norm K) (v / (σ • v)) = 1
      rw [map_div, div_eq_one]
      exact Units.ext (Algebra.norm_eq_of_algEquiv σ _).symm
  let U : Subgroup Lˣ := R.range.toSubgroup
  have sync (g : Gal(L/K)) (v : Gal(L/K) → A) :
      toMul (R (shift g v)) = g • toMul (R v) := hact g v
  have regular : Dry δ T U := by
    refine dry_regular gen (fun a => toMul (R a)) (toMul.injective.comp hinj)
      (by simp) (fun _ => .rfl) ?_ ?_
    · intro a
      rw [map_sub, toMul_sub, sync]
      rfl
    · intro a
      rw [map_sum, toMul_sum]
      simp_rw [sync]
      apply Units.ext
      change _ = Units.coeHom L _
      rw [map_prod]
      exact Algebra.norm_eq_prod_automorphisms K _
  obtain ⟨b, hb⟩ := NormedField.exists_one_lt_norm K
  let v : Kˣ := Units.mk0 b (norm_pos_iff.mp (zero_lt_one.trans hb))
  let x := incl v
  have large : 1 < ‖x.val‖ := by
    change 1 < ‖algebraMap K L b‖
    simpa using hb
  have finite : (U ⊔ Subgroup.zpowers x).index ≠ 0 := by
    refine Conjectures.M08.compact45 ?_ x ?_ large
    · exact Filter.mem_of_superset hnb (show U ≤ _ from le_sup_left)
    · exact (show Subgroup.zpowers x ≤ _ from le_sup_right) (Subgroup.mem_zpowers x)
  have sep (m : ℤ) (hm : x ^ m ∈ U) : m = 0 := by
    obtain ⟨a, ha⟩ := hm
    apply (zpow_right_strictMono₀ large).injective
    change ‖x.val‖ ^ m = ‖x.val‖ ^ (0 : ℤ)
    rw [zpow_zero, ← norm_zpow, ← Units.val_zpow_eq_zpow_val,
      ← show toMul (R a) = x ^ m from ha]
    exact hunit a
  have power : T x = x ^ Module.finrank K L := by
    change incl (Units.map (Algebra.norm K) (incl v)) = incl v ^ _
    rw [← map_pow]
    exact congrArg incl (Units.ext (Algebra.norm_algebraMap ..))
  rw [← Subgroup.relIndex_top_right, ← Subgroup.relIndex_map_map_of_injective _ _ inj,
    ← MonoidHom.range_comp, ← MonoidHom.range_eq_map, ← invariant]
  refine norm_index δ T exactness ?_ _ Module.finrank_pos.ne' x (fixed v) power U regular sep finite
  rintro _ ⟨a, rfl⟩
  exact fixed _
