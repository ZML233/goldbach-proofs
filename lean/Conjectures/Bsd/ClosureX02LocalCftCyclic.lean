import Mathlib

noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT.CFT.Local

open Subgroup

variable {X : Type} [CommGroup X]
    (D N : X →* X)

lemma step (P : Subgroup X) (hP : P.index ≠ 0)
    (hD : P.comap D = P ⊔ D.ker) (h : N.ker = D.range)
    (hN : N.range ≤ D.ker) (hNP : P.map N ≤ P) :
    N.range.relIndex D.ker = (P.map N).relIndex (P ⊓ D.ker) := by
  have key : (P.map N).relIndex N.range = P.relIndex D.ker := by
    rw [← index_comap, comap_map_eq, h]
    have hz : P.relIndex D.range ≠ 0 := mt index_eq_zero_of_relIndex_eq_zero hP
    apply mul_left_cancel₀ hz
    conv_rhs =>
      rw [← index_comap, hD, mul_comm, ← relIndex_sup_left, relIndex_mul_index le_sup_left]
    rw [← relIndex_sup_left, relIndex_mul_index le_sup_left]
  have le : P.map N ≤ P ⊓ D.ker := le_inf hNP ((P.map_le_range N).trans hN)
  have hz : P.relIndex D.ker ≠ 0 := mt index_eq_zero_of_relIndex_eq_zero hP
  apply mul_left_cancel₀ hz
  conv_rhs =>
    rw [mul_comm, ← inf_relIndex_right P, relIndex_mul_relIndex _ _ _ le inf_le_right]
  rw [← key, relIndex_mul_relIndex _ _ _ (map_le_range ..) hN]

lemma span_relIndex (H : Subgroup X) (x : X) (d : ℕ)
    (h : ∀ n : ℤ, x ^ n ∈ H ↔ (d : ℤ) ∣ n) : H.relIndex (zpowers x) = d := by
  have e : zpowers x = (zpowersHom X x).range := rfl
  have a : H.comap (zpowersHom X x) = AddSubgroup.toSubgroup (.zmultiples (d : ℤ)) := by
    ext n
    change x ^ n.toAdd ∈ H ↔ n.toAdd ∈ AddSubgroup.zmultiples (d : ℤ)
    rw [h, Int.mem_zmultiples_iff]
  rw [e, ← index_comap, a, AddSubgroup.index_toSubgroup, Int.index_zmultiples, Int.natAbs_natCast]

/-- Both Tate groups vanish on U. -/
structure Dry (U : Subgroup X) : Prop where
  downD : ∀ x ∈ U, D x ∈ U
  downN : ∀ x ∈ U, N x ∈ U
  upD : ∀ x ∈ U, N x = 1 → x ∈ U.map D
  upN : ∀ x ∈ U, D x = 1 → x ∈ U.map N

lemma norm_index (h : N.ker = D.range) (hN : N.range ≤ D.ker)
    (d : ℕ) (hd : d ≠ 0)
    (x : X) (hx : D x = 1) (hxN : N x = x ^ d)
    (U : Subgroup X) (dry : Dry D N U)
    (small : ∀ i : ℤ, x ^ i ∈ U → i = 0)
    (fin : (U ⊔ zpowers x).index ≠ 0) :
    N.range.relIndex D.ker = d := by
  let P := U ⊔ zpowers x
  have up : U ≤ P := le_sup_left
  have xp : zpowers x ≤ P := le_sup_right
  have xp' : x ∈ P := xp (mem_zpowers _)
  have pp : P.map N ≤ P :=
    map_le_iff_le_comap.mpr (sup_le
      (fun _ hy ↦ up (dry.downN _ hy))
      (zpowers_le.mpr (by rw [mem_comap, hxN]; exact pow_mem xp' _)))
  have hcom : P.comap D = P ⊔ D.ker := by
    refine le_antisymm ?_ (sup_le
      (sup_le (fun _ hy ↦ up (dry.downD _ hy))
        (zpowers_le.mpr (by rw [mem_comap, hx]; exact P.one_mem)))
      (fun _ hy ↦ by rw [mem_comap, D.mem_ker.mp hy]; exact P.one_mem))
    intro y hy
    obtain ⟨u, hu, _, ⟨j, rfl⟩, e⟩ := mem_sup.mp hy
    have n : N (D y) = 1 := N.mem_ker.mp (h.symm ▸ ⟨y, rfl⟩)
    have je : (d : ℤ) * j = 0 := by
      apply small
      have n' := n
      change u * (x ^ j) = D y at e
      rw [← e, map_mul, map_zpow, hxN] at n'
      rw [zpow_mul, zpow_natCast, eq_inv_of_mul_eq_one_right n']
      exact U.inv_mem (dry.downN _ hu)
    have hyU : D y ∈ U := by
      simpa [← e, (mul_eq_zero.mp je).resolve_left (by exact_mod_cast hd)]
    rw [← comap_map_eq]
    exact map_mono up (dry.upD _ hyU n)

  have eig : P ⊓ D.ker = P.map N ⊔ zpowers x := by
    refine le_antisymm ?_ (sup_le (le_inf pp ((P.map_le_range _).trans hN))
      (le_inf xp (zpowers_le.mpr hx)))
    rintro y ⟨hy, dy⟩
    obtain ⟨u, hu, j, hj, rfl⟩ := mem_sup.mp hy
    have dj : D j = 1 := show j ∈ D.ker from (zpowers_le.mpr hx) hj
    have du : D u = 1 := by simpa [dj] using D.mem_ker.mp dy
    exact mem_sup.mpr ⟨_, map_mono up (dry.upN _ hu du), _, hj, rfl⟩

  rw [step D N P fin hcom h hN pp, eig, relIndex_sup_left]
  refine span_relIndex _ _ _ (fun i ↦ ?_)
  constructor
  · rintro ⟨y, hy, e⟩
    obtain ⟨u, hu, _, ⟨j, rfl⟩, rfl⟩ := mem_sup.mp hy
    refine ⟨j, sub_eq_zero.mp (small _ ?_)⟩
    rw [zpow_sub, zpow_mul, zpow_natCast, ← hxN, ← map_zpow, ← e, map_mul, mul_inv_cancel_right]
    exact dry.downN _ hu
  · rintro ⟨j, rfl⟩
    rw [zpow_mul, zpow_natCast, ← hxN, ← map_zpow]
    exact ⟨_, zpow_mem xp' _, rfl⟩

end OAI.NumberTheory.RankCircuits.LT.CFT.Local

namespace OAI.NumberTheory.RankCircuits.LT.CFT.Local

open scoped Classical

variable {G A : Type} [Group G] [Fintype G] [AddCommGroup A]
    {σ : G}

def shift (g : G) (a : G → A) (h : G) := a (g⁻¹*h)

lemma shift_sum (a : G → A) (h : G) :
    (∑ g : G, shift g a) h = ∑ g : G, a g := by
  rw [Finset.sum_apply]
  exact (((Equiv.inv G).trans (Equiv.mulRight h)).sum_comp a)

omit [Fintype G] [AddCommGroup A] in
lemma constant (gen : ∀ g, g ∈ Subgroup.zpowers σ)
    (f : G → A) (e : ∀ g, f (σ*g) = f g) (g : G) : f g = f 1 := by
  obtain ⟨i, rfl⟩ := gen g
  change f (σ ^ i) = _
  induction i using Int.induction_on with
  | zero => simp
  | succ _ ih => rwa [add_comm, zpow_add, zpow_one, e]
  | pred _ ih =>
    rw [← e]
    rwa [sub_eq_add_neg, add_comm, zpow_add, zpow_neg_one, mul_inv_cancel_left]

lemma invariant (gen : ∀ g, g ∈ Subgroup.zpowers σ)
    (a : G → A) (ha : a = shift σ a) :
    ∃ b, ∑ g : G, shift g b = a := by
  refine ⟨Pi.single 1 (a 1), funext fun h => ?_⟩
  rw [shift_sum, constant gen a _ h]
  · simp [Pi.single_apply]
  · intro g
    simpa [shift] using congrFun ha (σ*g)

lemma coboundary (gen : ∀ g, g ∈ Subgroup.zpowers σ)
    (a : G → A) (ha : ∑ g, shift g a = 0) :
    ∃ b, b - shift σ b = a := by
  let d : (G → A) →+ (G → A) := {
    toFun b := b - shift σ b
    map_zero' := sub_self _
    map_add' x y := add_sub_add_comm x y _ _ }
  let q := QuotientAddGroup.mk' d.range
  suffices q a = 0 from (QuotientAddGroup.eq_zero_iff _).mp this
  have c (x : A) (g : G) : q (Pi.single g x) = q (Pi.single 1 x) := by
    refine constant gen (fun h => q (Pi.single h x)) ?_ g
    intro h
    have key : d (Pi.single h x) = Pi.single h x - Pi.single (σ*h) x := by
      change Pi.single h x - shift σ (Pi.single h x) = _
      congr 1
      funext k
      simp [shift, Pi.single_apply, inv_mul_eq_iff_eq_mul]
    symm
    rw [← sub_eq_zero, ← map_sub]
    exact (QuotientAddGroup.eq_zero_iff _).mpr ⟨_, key⟩
  have e : a = ∑ g, Pi.single g (a g) := by
    funext x; rw [Finset.sum_apply, Fintype.sum_pi_single]
  have ta : ∑ g, a g = 0 := by rw [← shift_sum a 1, ha]; rfl
  rw [e, map_sum]
  simp_rw [fun g => c (a g) g]
  rw [← map_sum]
  convert map_zero q
  funext g
  simp [Finset.sum_apply, Pi.single_apply, ta]

lemma dry_regular (gen : ∀ g, g ∈ Subgroup.zpowers σ)
    {X : Type} [CommGroup X] {D N : X →* X} {U : Subgroup X}
    (f : (G → A) → X) (inj : Function.Injective f)
    (z : f 0 = 1)
    (image : ∀ x, x ∈ U ↔ ∃ a, f a = x)
    (d : ∀ a, D (f a) = f (a - shift σ a))
    (n : ∀ a, N (f a) = f (∑ g, shift g a)) :
    Dry D N U := by
  have mem (a) : f a ∈ U := (image _).mpr ⟨_, rfl⟩
  constructor
  all_goals
    intro x hx
    obtain ⟨a, rfl⟩ := (image _).mp hx
  · rw [d]; apply mem
  · rw [n]; apply mem
  · rw [n, ← z, inj.eq_iff]
    intro ha
    obtain ⟨b, hb⟩ := coboundary gen a ha
    exact ⟨f b, mem _, by rw [d, hb]⟩
  · rw [d, ← z, inj.eq_iff, sub_eq_zero]
    intro ha
    obtain ⟨b, hb⟩ := invariant gen a ha
    exact ⟨f b, mem _, by rw [n, hb]⟩

end OAI.NumberTheory.RankCircuits.LT.CFT.Local

namespace OAI.NumberTheory.RankCircuits.LT.CFT.Local
open Filter Topology
open scoped Classical

variable {K L : Type} [NontriviallyNormedField K] [NontriviallyNormedField L]
  [NormedAlgebra K L] [FiniteDimensional K L] [IsGalois K L]

variable [CompleteSpace K]

private def read : (Gal(L/K) → K) ≃L[K] L :=
  (IsGalois.normalBasis K L).equivFun.symm.toContinuousLinearEquiv

private lemma read_shift (g : Gal(L/K)) (x : Gal(L/K) → K) :
    read (shift g x) = g (read x) := by
  change (IsGalois.normalBasis K L).equivFun.symm (shift g x) =
    g ((IsGalois.normalBasis K L).equivFun.symm x)
  rw [Module.Basis.equivFun_symm_apply, Module.Basis.equivFun_symm_apply, map_sum]
  rw [← Equiv.sum_comp (Equiv.mulLeft g)]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  rw [map_smul, Equiv.coe_mulLeft, shift, inv_mul_cancel_left,
    IsGalois.normalBasis_apply (g*h), IsGalois.normalBasis_apply h]
  rfl

variable [IsUltrametricDist K]

private lemma cube {B : Set L} (hb : B ∈ 𝓝 0) :
    ∃ (A : AddSubgroup K) (r : (Gal(L/K) → A) →+ L),
      Function.Injective r ∧ Set.range r ∈ 𝓝 0 ∧
      (∀ x, r x ∈ B) ∧
      ∀ g x, r (shift g x) = g (r x) := by
  have t : Tendsto (read (K := K) (L := L)) (𝓝 0) (𝓝 0) := by
    simpa using (read (K:=K) (L:=L)).continuous.tendsto 0
  obtain ⟨ε, hε, w⟩ := Metric.mem_nhds_iff.mp (t hb)
  let A : AddSubgroup K :=
    AddSubgroup.mk
      (AddSubmonoid.mk
        (AddSubsemigroup.mk {x | ‖x‖ < ε} (by
          intro a b ha hb
          exact (IsUltrametricDist.norm_add_le_max a b).trans_lt (max_lt ha hb)))
        (by simpa))
      (by simp)
  let r : (Gal(L/K) → A) →+ L := {
    toFun x := read (fun g => (x g).val)
    map_zero' := map_zero _
    map_add' x y := map_add _ (fun g => (x g).val) (fun g => (y g).val) }
  refine ⟨A, r, ?_, ?_, ?_, fun g x => read_shift g (fun h => (x h).val)⟩
  · exact fun _ _ h => funext fun g ↦ Subtype.ext (congrFun (read.injective h) g)

  · have s : Tendsto (read (K:=K) (L:=L)).symm (𝓝 0) (𝓝 0) := by
      simpa using (read (K:=K) (L:=L)).symm.continuous.tendsto 0
    filter_upwards [s (Metric.ball_mem_nhds _ hε)] with x hx
    rw [Set.mem_preimage, Metric.mem_ball, dist_zero_right, pi_norm_lt_iff hε] at hx
    exact ⟨fun g ↦ ⟨_, hx g⟩, read.apply_symm_apply x⟩
  · intro x
    refine w (a := fun g => (x g).val) ?_
    rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff hε]
    exact fun g => (x g).property

open NormedSpace Additive
variable [CharZero K] [CompleteSpace L]

lemma orbit
    (hr : 0 < (expSeries K L).radius)
    {T : Set L} (ht : T ∈ 𝓝 1) :
    ∃ (A : AddSubgroup K) (r : (Gal(L/K) → A) →+ Additive Lˣ),
      Function.Injective r ∧
      Set.range (fun x => toMul (r x)) ∈ 𝓝 1 ∧
      (∀ x, ((toMul (r x) : Lˣ) : L) ∈ T) ∧
      ∀ g x, toMul (r (shift g x)) = g • toMul (r x) := by
  have h : HasStrictFDerivAt exp (ContinuousLinearEquiv.refl K L : L →L[K] L) 0 :=
    hasStrictFDerivAt_exp_zero_of_radius_pos hr
  have m : map exp (𝓝 (0 : L)) = 𝓝 1 := by simpa using h.map_nhds_eq_of_equiv
  obtain ⟨A, c, hc, n, small, sync⟩ := cube (K := K)
    (inter_mem (Metric.eball_mem_nhds _ hr)
      (inter_mem h.eventually_left_inverse (mem_map.mp (m.symm ▸ ht))))
  let r : (Gal(L/K) → A) →+ Additive Lˣ := {
    toFun x := ofMul (isUnit_exp_of_mem_ball (small x).1).unit
    map_zero' := toMul.injective <| Units.ext <| show exp (c 0) = 1 by simp
    map_add' x y := toMul.injective <| Units.ext <| show exp (c (x+y)) = exp (c x) * exp (c y) by
      rw [map_add, exp_add_of_mem_ball (small x).1 (small y).1] }

  refine ⟨A, r, ?_, ?_, fun x ↦ (small x).2.2, ?_⟩
  · intro x y e
    have e' : exp (c x) = exp (c y) := congrArg (fun z ↦ (toMul z : Lˣ).val) e
    exact hc <| ((small x).2.1.symm.trans (congrArg _ e')).trans (small y).2.1
  · have j : Tendsto Units.val (𝓝 (1 : Lˣ)) (𝓝 1) :=
      Units.continuous_val.tendsto 1
    rw [← m] at j
    filter_upwards [j (image_mem_map n)] with u hu
    obtain ⟨_, ⟨x, rfl⟩, e⟩ := hu
    exact ⟨x, Units.ext e⟩
  · intro g x
    have cg : Continuous g :=
      g.toLinearEquiv.toLinearMap.continuous_of_finiteDimensional
    refine Units.ext (show exp (c (shift g x)) = g (exp (c x)) from ?_)
    rw [sync, map_exp_of_mem_ball g cg _ (small x).1]

end OAI.NumberTheory.RankCircuits.LT.CFT.Local

namespace OAI.NumberTheory.RankCircuits.LT.CFT.Local
open Filter Topology
open scoped Classical

variable {K L : Type} [NontriviallyNormedField K] [NontriviallyNormedField L]
  [NormedAlgebra K L] [FiniteDimensional K L] [IsGalois K L]

private lemma cocompact [ProperSpace L]
    {P : Subgroup Lˣ} (hp : (P : Set Lˣ) ∈ 𝓝 1)
    (x : Lˣ) (mem : x ∈ P) (hx : 1 < ‖x.val‖) :
    P.index ≠ 0 := by
  let a := ‖x.val‖
  let T := Metric.closedBall (0 : L) a \ Metric.ball 0 1
  let S := Units.val ⁻¹' T
  have c : IsCompact S := by
    rw [Units.isOpenEmbedding_val.isInducing.isCompact_iff,
      Set.image_preimage_eq_of_subset ?_]
    · exact (isCompact_closedBall _ _).diff Metric.isOpen_ball
    · exact fun y hy ↦ ⟨Units.mk0 y (by rintro rfl; exact hy.2 (by simp)), rfl⟩
  have u : Set.univ = QuotientGroup.mk' P '' S := by
    refine Set.Subset.antisymm (fun q _ ↦ ?_) (Set.subset_univ _)
    obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective P q
    obtain ⟨n, l, r⟩ := exists_mem_Ico_zpow (norm_pos_iff.mpr y.ne_zero) hx
    refine ⟨y/x^n, ?_, ?_⟩
    · simp only [S, T, Set.mem_preimage, Set.mem_sdiff, Metric.mem_closedBall,
        Metric.mem_ball, dist_zero_right, not_lt, Units.val_div_eq_div_val,
        Units.val_zpow_eq_zpow_val, norm_div, norm_zpow]
      have ha : 0 < a := zero_lt_one.trans hx
      rw [add_comm, zpow_add₀ ha.ne', zpow_one] at r
      exact ⟨(div_le_iff₀ (zpow_pos ha n)).mpr r.le, (one_le_div (zpow_pos ha n)).mpr l⟩
    · rw [map_div, map_zpow,
        show QuotientGroup.mk' P x = 1 from (QuotientGroup.eq_one_iff x).mpr mem, one_zpow, div_one]

  have : CompactSpace (Lˣ ⧸ P) := ⟨u.symm ▸ c.image QuotientGroup.continuous_mk⟩
  have : DiscreteTopology (Lˣ ⧸ P) :=
    QuotientGroup.discreteTopology_iff.mpr (P.isOpen_of_mem_nhds hp)
  have : Finite (Lˣ ⧸ P) := finite_of_compact_of_discrete
  rw [P.index_eq_card]
  exact Nat.card_pos.ne'

open Additive

lemma cyclic [CharZero K] [CompleteSpace K]
    [ProperSpace L] [IsUltrametricDist K] [IsUltrametricDist L]
    (hr : 0 < (NormedSpace.expSeries K L).radius)
    (σ : Gal(L/K)) (gen : ∀ g, g ∈ Subgroup.zpowers σ) :
    (Units.map (Algebra.norm K (S := L))).range.index = Module.finrank K L := by
  let i := Units.map (algebraMap K L).toMonoidHom
  have hi : Function.Injective i := fun _ _ e ↦
    Units.ext ((algebraMap K L).injective (congrArg Units.val e))
  let N := i.comp (Units.map (Algebra.norm K (S := L)))
  let D := MonoidHom.id _ / Units.map (σ : L →* L)
  have kerD : D.ker = i.range := by
    ext y
    change y / (σ • y) = 1 ↔ ∃ x, i x = y
    rw [div_eq_one, eq_comm]
    constructor
    · intro e
      obtain ⟨x, hx⟩ := (IsGalois.mem_range_algebraMap_iff_fixed y.val).mpr (fun g ↦
        congrArg Units.val (smul_eq_self_of_mem_zpowers (gen g) e))
      exact ⟨Units.mk0 x (fun h ↦ y.ne_zero (by rw [← hx, h, map_zero])), Units.ext hx⟩
    · rintro ⟨x, rfl⟩
      exact Units.ext (σ.commutes x)

  have valD (v : Lˣ) : (D v).val = v.val / σ v.val :=
    Units.val_div_eq_div_val v (σ • v)
  have exactN : N.ker = D.range := by
    ext y
    rw [N.mem_ker, MonoidHom.comp_apply, map_eq_one_iff _ hi]
    constructor
    · intro e
      have : IsCyclic Gal(L/K) := isCyclic_iff_exists_zpowers_eq_top.mpr
        ⟨σ, eq_top_iff.mpr (fun x _ ↦ gen x)⟩
      obtain ⟨v, hv⟩ := groupCohomology.exists_div_of_norm_eq_one gen
        (show Algebra.norm K y.val = 1 from congrArg Units.val e)
      exact ⟨v, Units.ext ((valD v).trans hv)⟩
    · rintro ⟨v, rfl⟩
      change Units.map (Algebra.norm K) (v / (σ • v)) = 1
      rw [map_div, div_eq_one]
      exact Units.ext (Algebra.norm_eq_of_algEquiv σ _).symm

  rw [← Subgroup.relIndex_top_right,
    ← Subgroup.relIndex_map_map_of_injective _ _ hi,
    ← MonoidHom.range_comp, ← MonoidHom.range_eq_map, ← kerD]

  obtain ⟨u, hu⟩ := NormedField.exists_one_lt_norm K
  let v : Kˣ := Units.mk0 u (norm_pos_iff.mp (zero_lt_one.trans hu))
  let x := i v
  have hx : D x = 1 := D.mem_ker.mp (kerD.symm ▸ ⟨_, rfl⟩)
  have hxN : N x = x ^ Module.finrank K L := by
    change i (Units.map (Algebra.norm K) x) = i v ^ _
    rw [← map_pow]
    exact congrArg _ (Units.ext (Algebra.norm_algebraMap ..))
  have hx' : 1 < ‖x.val‖ := by
    change 1 < ‖algebraMap K L u‖
    simpa using hu
  have T : {x : L | ‖x‖ = 1} ∈ 𝓝 1 := by
    filter_upwards [Metric.ball_mem_nhds _ zero_lt_one] with z hz
    rw [Metric.mem_ball, dist_eq_norm] at hz
    have e : ‖z + -1‖ < max ‖z‖ ‖(-1 : L)‖ := lt_max_of_lt_right (by simpa [← sub_eq_add_neg])
    simpa using IsUltrametricDist.norm_eq_of_add_norm_lt_max e
  obtain ⟨A, r, inj, n, small, sync⟩ := orbit hr T
  let U : Subgroup Lˣ := r.range.toSubgroup
  refine norm_index D N exactN ?_ _ Module.finrank_pos.ne' x hx hxN U ?_ ?_ ?_
  · rw [kerD]; exact fun _ ⟨_, e⟩ ↦ ⟨_, e⟩
  · refine dry_regular gen (fun a => toMul (r a))
      (toMul.injective.comp inj) (by simp) (fun _ ↦ .rfl) ?_ ?_
    · intro a
      rw [map_sub, toMul_sub, sync]
      rfl
    · intro a
      have e : N (toMul (r a)) = ∏ g : Gal(L/K), g • toMul (r a) := by
        apply Units.ext
        change _ = Units.coeHom L _
        rw [map_prod]
        exact Algebra.norm_eq_prod_automorphisms K _
      rw [e, map_sum, toMul_sum]
      simp_rw [sync]
  · intro j hj
    obtain ⟨a, h⟩ := hj
    have eq : ‖x.val‖ ^ j = 1 := by
      rw [← norm_zpow, ← Units.val_zpow_eq_zpow_val]
      rw [← show toMul (r a) = x ^ j from h]
      exact small a
    rw [← zpow_zero ‖x.val‖] at eq
    exact (zpow_right_strictMono₀ hx').injective eq
  · apply cocompact _ x _ hx'
    · exact mem_of_superset n (show U ≤ _ from le_sup_left)
    · exact (show Subgroup.zpowers x ≤ _ from le_sup_right) (Subgroup.mem_zpowers x)

end OAI.NumberTheory.RankCircuits.LT.CFT.Local

theorem Conjectures.Bsd.ClosureX02LocalCftCyclic : (by classical exact ∀ {K L : Type} [NontriviallyNormedField K] [NontriviallyNormedField L] [NormedAlgebra K L]
  [FiniteDimensional K L] [IsGalois K L] [CharZero K] [CompleteSpace K]
  [ProperSpace L] [IsUltrametricDist K] [IsUltrametricDist L],
  0 < (NormedSpace.expSeries K L).radius → ∀ (σ : Gal(L/K)), (∀ g, g ∈ Subgroup.zpowers σ) →
  (Units.map (Algebra.norm K (S := L))).range.index = Module.finrank K L)  := by
  classical
  intro K L _ _ _ _ _ _ _ _ _ _ hr σ gen
  exact OAI.NumberTheory.RankCircuits.LT.CFT.Local.cyclic hr σ gen
