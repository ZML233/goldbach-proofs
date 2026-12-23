import Mathlib
import Conjectures.Erdos.MerelAllDimensions.M040

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Anthropic, PBC
Adapted for the uniform torsion theorem from lsernau/abc-lean
at 6b1a33c1a32933e35fb9584b09ac00f74f4eea16, from Alpöge et al.
Files grouped, scopes adjusted and automation replaced by ordinary proofs.
See the root file for credits and notices.
-/

-- New.ModP.Family.Steps
section
open Function Filter Topology Set Discrete CatZeroCone MetricLattice MeasureTheory
open scoped NNReal RealInnerProductSpace
noncomputable section
namespace ModP.CenteredFamily
open IsSelfAbsorbing Indicator
variable {X : Type*} [CatZeroCone X] [EntropyCone X] {Γ Δ : Type}
  [Finite Γ] [Finite Δ] [AddCommGroup Γ] [AddCommGroup Δ] {x y : CenteredFamily X Γ}
  {w : CenteredFamily X Δ} {e : Indicator X Γ} {g : Δ →+ Γ} {a b c θ ϱ : ℝ≥0}
def step (x : CenteredFamily X Γ) (θ : ℝ≥0) : Indicator X Γ := sSup {e | θ • e.family ≤ x}
theorem smul_step_le : θ • (x.step θ).family ≤ x := by
  let S := {e : Indicator X Γ | θ • e.family ≤ x}
  have closed : IsClosed S :=
    isClosed_leAlong (isUniformEmbedding_family.uniformContinuous.continuous.const_smul θ)
      continuous_const
  have joins : SupClosed S := fun e he e' he' =>
    show θ • e.family.joinAlong e'.family id ≤ x by
      rw [smul_joinAlong]
      exact joinAlong_leAlong (g := .id Γ) he he'
  have nonempty : S.Nonempty := ⟨⊥, by simp [S, zero_le]⟩
  exact closed.sInf_mem_of_directedOn (L := _ᵒᵈ) subset_rfl nonempty joins.directedOn
theorem le_step_iff : e ≤ x.step θ ↔ θ • e.family ≤ x :=
  ⟨fun le => le_trans (le.smul θ) smul_step_le, fun le => le_sSup le⟩
theorem restrict_le_step_iff : e.restrict g ≤ w.step θ ↔ LeAlong g (θ • e.family) w := by
  rw [le_step_iff, Indicator.restrict, smul_joinAlong, family_bot, smul_zero]
  exact restrict_leAlong_iff
theorem LeAlong.step (le : LeAlong g x w) (θ : ℝ≥0) : (x.step θ).restrict g ≤ w.step θ :=
  restrict_le_step_iff.2 (.of_le_left smul_step_le le)
theorem step_le_step (le : x ≤ y) (ge : b ≤ a) : x.step a ≤ y.step b :=
  le_step_iff.2 (le_trans (smul_mono ge le_self) (le_trans smul_step_le le))
theorem step_smul (ne : c ≠ 0) : (c • x).step (c * θ) = x.step θ :=
  eq_of_forall_le_iff fun _ => by
    simp only [le_step_iff, mul_smul]
    exact ⟨fun le => by simpa [ne] using! le.smul c⁻¹, (·.smul c)⟩
theorem step_le_of_le_coneAdd (le : x ≤ (ConeAdd.coneAdd (ϱ • e.family) (a • 1))) (lt : a < θ) : x.step θ ≤ e := by
  set f := x.step θ
  have high : θ • f.family ≤ x := smul_step_le
  have outside : θ * relVal f e ≤ a * relVal f e := by
    have exchanged := exchange (le_trans high le) (family_mono (inf_le_left : f ⊓ e ≤ f)) le_self
    simp only [inner_add_smul_one, CatZeroCone.inner_smul_right, inner_family, inner_family_one,
      inf_idem, inf_right_idem, inf_of_le_left (inf_le_left (a := f))] at exchanged
    rw [relVal]
    linarith
  exact relVal_nonpos_iff.1 (by nlinarith [NNReal.coe_lt_coe.2 lt])
theorem step_eq_bot (le : x ≤ ϱ • 1) (lt : ϱ < θ) : x.step θ = ⊥ :=
  bot_unique (step_le_of_le_coneAdd (ϱ := 0) (le.coneAdd_left _) lt)
theorem step_le_of_tendsto {s : ℝ≥0 → Indicator X Γ} (pos : 0 < θ)
    (limit : Tendsto s (𝓝[<] θ) (𝓝 e)) (off : ∀ a, x ≤ (ConeAdd.coneAdd (ϱ • (s a).family) (a • 1))) :
    x.step θ ≤ e :=
  have := nhdsLT_neBot_of_exists_lt ⟨0, pos⟩
  ge_of_tendsto limit (eventually_nhdsWithin_of_forall fun a => step_le_of_le_coneAdd (off a))
variable [x.IsSelfAbsorbing] [y.IsSelfAbsorbing] [w.IsSelfAbsorbing]
theorem le_smul_of_inner_one_le (le : y ≤ ϱ • 1) (mass : ⟪y, 1⟫ ≤ ⟪y, e.family⟫) :
    y ≤ ϱ • e.family :=
  le_of_inner_le le (e.le_one.smul ϱ) <| by
    grw [CatZeroCone.inner_smul_right, mass, CatZeroCone.inner_smul_right]
theorem inner_le_inner_meet_add {k} (le : x ≤ (ConeAdd.coneAdd k (θ • 1))) :
    ⟪y, x⟫ ≤ ⟪y, x.meetAlong (θ • 1)⟫ + ⟪y, k⟫ := by
  simpa [inner_add_smul_one, CatZeroCone.inner_smul_right, ← add_assoc] using
    inner_add_inner_le_inner_meet_add le le_coneAdd_self le_self le_self
omit [x.IsSelfAbsorbing] in
theorem isSubcone_inner_smul_one_le : IsSubcone {u | ⟪u, θ • 1⟫ ≤ ⟪u, x⟫} where
  isClosed := isClosed_le (continuous_id.coneInner continuous_const)
    (continuous_id.coneInner continuous_const)
  zero_mem := by simp
  smul_mem a u h := by
    grw [mem_ofPred_eq, CatZeroCone.inner_smul_left, h.out, CatZeroCone.inner_smul_left]
  coneAdd_mem u h u' h' := by
    have additive : ⟪θ • 1, (ConeAdd.coneAdd u u')⟫ = ⟪θ • 1, u⟫ + ⟪θ • 1, u'⟫ := splits_smul_one ..
    grw [mem_ofPred_eq, inner_comm, additive, inner_comm _ x, ← inner_add_inner_le]
    simpa only [inner_comm u, inner_comm u'] using add_le_add h.out h'.out
theorem le_smul_step_of_inner_le (hx : x ≤ θ • 1) (hy : y ≤ ϱ • 1)
    (vanishes : ⟪y, θ • 1⟫ ≤ ⟪y, x⟫) : y ≤ ϱ • (x.step θ).family := by
  let C := {u | u ≤ u} ∩ {u | ⟪u, θ • 1⟫ ≤ ⟪u, x⟫}
  have cone : IsSubcone C := isSubcone_le_self.inter isSubcone_inner_smul_one_le
  let := cone.catZeroCone
  have j : IsConeEmbedding (Subtype.val : C → _) := ⟨fun _ _ => rfl⟩
  let s := (j.nearest 1).1
  obtain ⟨self, high⟩ : s ≤ s ∧ ⟪s, θ • 1⟫ ≤ ⟪s, x⟫ := (j.nearest 1).2
  have mass : ⟪1, s⟫ = ‖s‖ ^ 2 := j.inner_apply_nearest 1
  have carries (u) (hu : u ∈ C) : ⟪1, u⟫ ≤ ⟪s, u⟫ := j.inner_le_inner_nearest 1 ⟨u, hu⟩
  let m := s.meetAlong 1
  have below : m ≤ s := meetAlong_le self
  have high' : ⟪m, θ • 1⟫ ≤ ⟪m, x⟫ := by linarith [exchange hx below self]
  have nearest : dist 1 s ^ 2 + dist s m ^ 2 ≤ dist 1 m ^ 2 :=
    j.dist_sq_add_le 1 ⟨m, meetAlong_mono self one_le_one, high'⟩
  have le_one : s ≤ 1 := le_of_dist_sq_add_le one_le_one nearest
  have : s.IsSelfAbsorbing := .of_le self le_one
  let e : Indicator X Γ := ⟨s, self, le_one, (inner_comm ..).trans mass⟩
  have inside : e ≤ x.step θ :=
    le_step_iff.2 (le_of_inner_le (le_one.smul θ) hx (cone.smul_mem θ s ⟨self, high⟩).2)
  have seen : ⟪y, 1⟫ ≤ ⟪y, e.family⟫ := by
    simpa only [inner_comm y] using carries y ⟨le_self, vanishes⟩
  exact le_trans (le_smul_of_inner_one_le hy seen) ((family_mono inside).smul ϱ)
theorem le_smul_step_coneAdd (le : x ≤ (ConeAdd.coneAdd (ϱ • 1) (θ • 1))) : x ≤ (ConeAdd.coneAdd (ϱ • (x.step θ).family) (θ • 1)) := by
  obtain ⟨k, join⟩ : ∃ k, (ConeAdd.coneAdd k (θ • 1)) = x.joinAlong (θ • 1) (AddMonoidHom.id Γ) :=
    exists_coneAdd_smul_one_eq le_joinAlong_right
  let m := x.meetAlong (θ • 1)
  have x_le : x ≤ (ConeAdd.coneAdd k (θ • 1)) := join ▸ leAlong_joinAlong_left
  have least {u} (le : x ≤ (ConeAdd.coneAdd u (θ • 1))) : k ≤ u :=
    .of_add_smul_one (θ := θ) (join ▸ joinAlong_leAlong le le_coneAdd_self)
  have : k.IsSelfAbsorbing := ⟨least x_le, ϱ, least le⟩
  have parts : ‖x‖ ^ 2 ≤ ⟪x, (ConeAdd.coneAdd m k)⟫ := by
    grw [← inner_self, inner_le_inner_meet_add x_le, inner_add_inner_le]
  have shorter : ‖x‖ ^ 2 ≤ ‖(ConeAdd.coneAdd m k)‖ ^ 2 := by linarith [two_mul_inner_le x ((ConeAdd.coneAdd m k))]
  have modular : ‖m‖ ^ 2 + ‖(ConeAdd.coneAdd k (θ • 1))‖ ^ 2 = ‖x‖ ^ 2 + ‖θ • (1 : CenteredFamily X Γ)‖ ^ 2 :=
    join ▸ norm_meetAlong_sq_add x (θ • 1) (.id Γ)
  have vanishes : ⟪k, θ • 1⟫ ≤ ⟪k, m⟫ := by
    linarith [norm_coneAdd_sq k (θ • 1), norm_coneAdd_sq m k, inner_comm m k]
  have supported : k ≤ ϱ • (m.step θ).family :=
    le_smul_step_of_inner_le meet_le_right (least le) vanishes
  have incl : m.step θ ≤ x.step θ := step_le_step meet_le_left le_rfl
  exact le_trans x_le (coneAdd_le_coneAdd
    (le_trans supported ((family_mono incl).smul ϱ)) le_self)
theorem inner_meet_sub_le (a b : ℝ≥0) :
    ⟪y, x.meetAlong (b • 1)⟫ - ⟪y, x.meetAlong (a • 1)⟫ ≤ (b - a) * ⟪y, (x.step a).family⟫ := by
  let m (θ : ℝ≥0) := x.meetAlong (θ • 1)
  set f := x.step a
  obtain le | le := le_total b a
  ·
    let u := (m b).meetAlong (a • f.family)
    have vanishes : ⟪u, 1⟫ ≤ ⟪u, f.family⟫ := by
      simpa [CatZeroCone.inner_smul_left, inner_family, inner_family_one] using
        exchange f.le_one (meet_le_right : u ≤ _) le_self
    have meet : u ≤ b • f.family := le_smul_of_inner_one_le (meetAlong_le meet_le_right) vanishes
    have cut : m b ≤ m a := meetAlong_mono le_self (smul_mono le one_le_one)
    have high : a • f.family ≤ m a := leAlong_meetAlong smul_step_le (f.le_one.smul a)
    have super := calc ⟪y, m b⟫ + ⟪y, a • f.family⟫
      _ ≤ ⟪y, u⟫ + ⟪y, m a⟫ := inner_add_inner_le_inner_meet_add cut high le_self le_self
      _ ≤ ⟪y, b • f.family⟫ + ⟪y, m a⟫ := add_le_add (IsSelfAbsorbing.inner_le_inner meet) le_rfl
    simp only [CatZeroCone.inner_smul_right] at super
    linarith
  ·
    obtain ⟨c, eq⟩ := le_iff_exists_add'.1 le
    have bounded : m b ≤ (ConeAdd.coneAdd (c • 1) (a • 1)) := by
      rw [smul_coneAdd_smul, ← eq]
      exact meet_le_right
    have off : m b ≤ (ConeAdd.coneAdd (c • f.family) (a • 1)) :=
      le_trans (le_smul_step_coneAdd bounded)
        (coneAdd_le_coneAdd ((family_mono (show (m b).step a ≤ f from
          step_le_step meet_le_left le_rfl)).smul c) le_self)
    have meet : (m b).meetAlong (a • 1) ≤ m a := meetAlong_mono meet_le_left le_self
    calc ⟪y, m b⟫ - ⟪y, m a⟫
      _ ≤ ⟪y, c • f.family⟫ := by grw [inner_le_inner_meet_add off, IsSelfAbsorbing.inner_le_inner (x := y) meet, add_sub_cancel_left]
      _ = _ := by simp [CatZeroCone.inner_smul_right, eq]
theorem inner_eq_integral_step : ⟪y, x⟫ = ∫ a in Ioi (0 : ℝ), ⟪y, (x.step a.toNNReal).family⟫ := by
  obtain ⟨ϱ, le⟩ := exists_le (x := x)
  let φ (a : ℝ) := ⟪y, x.meetAlong (a.toNNReal • 1)⟫
  let g (a : ℝ) := ⟪y, (x.step a.toNNReal).family⟫
  calc ⟪y, x⟫ = φ ϱ - φ 0 := by
        simp [φ, le.meetAlong_eq, meetAlong_zero]
    _ = ∫ a in Ioc (0 : ℝ) ϱ, g a := by
        rw [← intervalIntegral.integral_of_le ϱ.coe_nonneg,
          (integral_supergradient ϱ.coe_nonneg fun s hs t ht => ?_).2]
        simpa [hs.le, ht.le] using inner_meet_sub_le s.toNNReal t.toNNReal
    _ = ∫ a in Ioi (0 : ℝ), g a := by
        refine (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
          Ioc_subset_Ioi_self fun a mem => ?_).symm
        simp [g, step_eq_bot le (Real.lt_toNNReal_iff_coe_lt.2 (by grind : ↑ϱ < a))]
theorem inner_eq_integral : ⟪x, y⟫ =
    ∫ a in Ioi (0 : ℝ), ∫ b in Ioi (0 : ℝ), val (x.step a.toNNReal ⊓ y.step b.toNNReal) := by
  simp only [← inner_family, ← inner_eq_integral_step, inner_comm _ y]
theorem step_meetAlong : (x.meetAlong w g).step θ = x.step θ ⊓ (w.step θ).preimage g :=
  eq_of_forall_le_iff fun _ => by
    rw [le_inf_iff, ← gc_restrict_preimage X g, restrict_le_step_iff, le_step_iff, le_step_iff]
    exact leAlong_meetAlong_iff (f := .id Γ)
theorem step_kernel (pos : 0 < θ) : (x.kernel g).step θ = (x.step θ).kernel g := by
  rw [step_meetAlong, step_eq_bot (zero_le _) pos]
theorem ker_step_le {z : CenteredFamily X (Γ × Δ)} [z.IsSelfAbsorbing] (pos : 0 < θ) :
    (z.step θ).ker ≤ z.ker.step θ := by
  have read : LeAlong (AddMonoidHom.inr Γ Δ) (z.kernel (.inl Γ Δ)) z.ker :=
    z.kernel_inl ▸ .prod_left .zero_left le_self
  simpa only [step_kernel pos] using read.step θ
theorem eq_of_step (eq : ∀ θ > 0, x.step θ = y.step θ) : x = y := by
  have same (u : CenteredFamily X Γ) [u.IsSelfAbsorbing] : ⟪u, x⟫ = ⟪u, y⟫ := by
    rw [inner_eq_integral_step, inner_eq_integral_step (x := y)]
    refine setIntegral_congr_fun measurableSet_Ioi fun a pos => ?_
    simp only [eq _ (Real.toNNReal_pos.2 pos)]
  exact eq_of_inner_self_le (same x).le (same y).ge
theorem leAlong_of_step (le : ∀ θ > 0, (x.step θ).restrict g ≤ w.step θ) : LeAlong g x w :=
  leAlong_of_meetAlong_eq <| eq_of_step fun θ pos => by
    rw [step_meetAlong, inf_eq_left.2 ((gc_restrict_preimage X g).le_u (le θ pos))]
theorem tendsto_step : Tendsto x.step (𝓝[<] θ) (𝓝 (x.step θ)) :=
  Antitone.continuousWithinAt_Iio_of_iInf_le (fun _ _ => step_le_step le_self) <|
    le_step_iff.2 <| smul_le_of_forall_lt fun a lt => le_step_iff.1 (iInf₂_le a lt)
theorem step_coneAdd_smul_le (pos : 0 < θ) : ((ConeAdd.coneAdd x (c • e.family))).step θ ≤ x.step θ ⊔ e := by
  obtain ⟨ϱ, le⟩ := exists_le (x := x)
  refine step_le_of_tendsto (ϱ := ϱ + c) pos (tendsto_step.sup_nhds tendsto_const_nhds) fun a => ?_
  let f := x.step a ⊔ e
  have off : x ≤ (ConeAdd.coneAdd (ϱ • f.family) (a • 1)) :=
    le_trans (le_smul_step_coneAdd (θ := a) (le.coneAdd_right _))
      (coneAdd_le_coneAdd ((family_mono le_sup_left).smul ϱ) le_self)
  have sum : (ConeAdd.coneAdd x (c • e.family)) ≤ (ConeAdd.coneAdd (ConeAdd.coneAdd (ϱ • f.family) (a • 1)) (c • f.family)) :=
    coneAdd_le_coneAdd off ((family_mono le_sup_right).smul c)
  have reorder : (ConeAdd.coneAdd (ConeAdd.coneAdd (ϱ • f.family) (c • f.family)) (a • 1)) = (ConeAdd.coneAdd (ConeAdd.coneAdd (ϱ • f.family) (a • 1)) (c • f.family)) :=
    (splits_smul_one ..).coneAdd_right_comm
  rwa [← reorder, smul_coneAdd_smul] at sum
theorem step_restrict (pos : 0 < θ) : (x.restrict g).step θ = (x.step θ).restrict g := by
  obtain ⟨ϱ, le⟩ := exists_le (x := x)
  let s (a) := (x.step a).restrict g
  have off (a) : x.restrict g ≤ (ConeAdd.coneAdd (ϱ • (s a).family) (a • 1)) := by
    have before : x ≤ (ConeAdd.coneAdd (ϱ • (x.step a).family) (a • 1)) := le_smul_step_coneAdd (le.coneAdd_right _)
    exact restrict_leAlong_iff.2 <| .of_le_left before <|
      (leAlong_joinAlong_left.smul ϱ).leAlong_coneAdd (leAlong_smul_one le_self g)
  have limit : Tendsto s (𝓝[<] θ) (𝓝 (s θ)) := (continuous_restrict.tendsto _).comp tendsto_step
  exact le_antisymm (step_le_of_tendsto pos limit off) (leAlong_joinAlong_left.step θ)
theorem exists_step_eq {s : ℝ≥0 → Indicator X Γ} (anti : Antitone s)
    (left : ∀ θ, Tendsto s (𝓝[<] θ) (𝓝 (s θ))) (top : s 0 = ⊤) (bot : s ϱ = ⊥) :
    ∃ (x : CenteredFamily X Γ) (_ : x.IsSelfAbsorbing), x.step = s := by
  let z (a) := (ConeAdd.coneAdd (ϱ • (s a).family) (a • 1))
  have bound (θ a) : θ • (s θ).family ≤ z a := by
    obtain le | le := le_total θ a
    · exact le_trans (smul_mono le (s θ).le_one) le_coneAdd_self

    obtain le' | le' := le_total θ ϱ
    · exact le_trans (smul_mono le' (family_mono (anti le))) (le_self.coneAdd_right _)

    · simp [le_bot_iff.1 ((anti le').trans_eq bot), zero_le]
  obtain ⟨x, self, below, greatest⟩ :=
    exists_isGLB (mem_range_self (f := z) 0) (forall_mem_range.2 inferInstance)
  refine ⟨x, self, funext fun θ => le_antisymm ?_ ?_⟩
  · obtain rfl | pos := eq_zero_or_pos θ
    · exact le_top.trans_eq top.symm
    · exact step_le_of_tendsto pos (left θ) fun a => below (mem_range_self a)
  · exact le_step_iff.2 (greatest (forall_mem_range.2 (bound θ)))
end ModP.CenteredFamily
end
end

-- New.Model.Gaussian.Rank.Tails
section
open Real Discrete Set Matrix
open scoped NNReal
noncomputable section
namespace Gaussian.GaussianRank
variable {O κ κ' ι ι' : Type} [CommRing O] [Fintype κ] [Fintype κ'] [Fintype ι] [Fintype ι']
    (N : GaussianRank O) (b : κ → Label) (a : ι → Label)
abbrev rankAllOnes : ℝ := N.rank b a (.of fun _ _ => 1)
variable {b a} in
theorem rankAllOnes_mono {b' : κ' → _} {a' : ι' → _} (rows : ∀ k', ∃ k, b' k' ≤ b k)
    (columns : ∀ i', ∃ i, a' i' ≤ a i) : N.rankAllOnes b' a' ≤ N.rankAllOnes b a := by
  choose e rows using rows
  choose f columns using columns
  exact N.rank_submatrix_le b a _ e f rows columns
theorem pairLogVolume_dilationSlope (δ p r) : (N.dilationSlope δ).pairLogVolume p r =
    (N.rankAllOnes (0 : Unit → Label) (δ • Sum.elim (fun _ : Unit => p) fun _ : Unit => (0, r)) - 1) / δ := by
  have row : (1 : Matrix Unit Unit O).bordered = .of fun _ _ => 1 := by simp [← Matrix.ext_iff]
  simp [ValuedModule.LogVolume.pairLogVolume, dilationSlope, row]
theorem pairLogVolume_sub_le_of_small_scale (p) {h : ℝ} (nonpos : h ≤ 0) {δ} (hδ : δ ∈ Ioc 0 1) :
    let M (δ) := (N.dilationSlope δ).pairLogVolume p
    M 1 0 - M 1 h ≤ M δ 0 - M δ h := by
  let A (r : ℝ) := Sum.elim (fun _ : Unit => p) fun _ : Unit => (0, r)
  let R (a : Unit → _) := N.rankAllOnes (0 : Unit → Label) (Sum.elim a (δ • A h))
  have submodular : N.rankAllOnes (0 : Unit → Label) (δ • A h) + N.rankAllOnes (0 : Unit → Label) (A 0) ≤ R (fun _ => p) + R (0 : Unit → Label) := by
    convert N.add_rank_fromCols_le (ι := Unit) (0 : Unit → Label) _ (0 : Unit → Label) (.of 1) (δ • A h) (.of 1) _ <;>
      simp [← Matrix.ext_iff]
  have convex : R (fun _ => p) ≤ (1 - δ) * N.rankAllOnes (0 : Unit → Label) (A 0) + δ * N.rankAllOnes (0 : Unit → Label) (A h) := by
    refine (N.rank_smul_le hδ.2 ..).trans ?_
    gcongr
    · simpa using hδ.2
    all_goals exact N.rankAllOnes_mono (by simp) (by simp [A, Prod.le_def])
  have raised : R (0 : Unit → Label) ≤ N.rankAllOnes (0 : Unit → Label) (δ • A 0) := N.rankAllOnes_mono (by simp)
    (by simp [A, Prod.le_def, smul_nonpos_of_nonneg_of_nonpos zero_le nonpos])
  simp only [pairLogVolume_dilationSlope, ← sub_div, one_smul, NNReal.coe_one, div_one]
  rw [le_div_iff₀' (mod_cast hδ.1)]
  linarith
variable (g : LocalPerm)
theorem pairLogVolume_le (y r) {δ} (hδ : δ ∈ Ioc 0 1) :
    (N.dilationSlope δ).pairLogVolume (frame g y) r ≤ laplace y + (exp r - 1) := by
  let c : Unit ⊕ Unit → _ := Sum.elim (fun _ => y) fun _ => (0, r)
  calc _ = N.dilationSlope δ _ (frames (fun _ => g) c) := congrArg _ (by simp [c, funext_iff])
    _ ≤ ∑ k, laplace (c k) - Fintype.card Unit :=
        (N.dilationSlope_mem_Icc _ c (bordered_mulVec_surjective 1) hδ).2
    _ = _ := by simp [c, add_sub_assoc]
set_option maxHeartbeats 800000 in
theorem laplace_add_le_rankAllOnes_add (y) (d : ℝ) :
    laplace y + 2 * (exp d * laplace (-((1 / 2 : ℝ) • y))) ≤
      N.rankAllOnes (0 : Unit → Label) (Sum.elim (fun _ : Unit => frame g y) (0 : Unit → Label)) + 2 * exp d + exp (2 * d) * laplace (-y) := by
  let r := (y.1, d - y.2)
  let E (s t : ℝ) := N.rank (fun _ : Unit => frame g (s • r)) (fun _ : Unit => frame g (t • y)) 1
  have entry (s t) : E s t = exp (s * d) * laplace ((t - s) • y) := by
    simp [E, N.rank_frame_one, r, laplace, ← sub_smul, ← exp_add]
    ring
  let z (θ : ℝ) : (Unit ⊕ Unit → _) × (Unit ⊕ Unit → _) :=
    (Sum.elim 0 fun _ => (2 * θ) • r, Sum.elim (fun _ => y) fun _ => θ • y)
  let R (θ) := N.rankAllOnes (frame g ∘ (z θ).1) (frame g ∘ (z θ).2)
  have convex : R (1 / 2) ≤ 1 / 2 * R 0 + 1 / 2 * R 1 := by
    have mean : z (1 / 2) = (1 / 2 : ℝ) • z 0 + (1 / 2 : ℝ) • z 1 := by
      norm_num [z, funext_iff, ← add_smul, smul_smul]
      simpa only [add_halves, one_smul] using add_smul (1 / 2 : ℝ) (1 / 2 : ℝ) y
    simp only [R, mean]
    exact (N.convexOn_prod (fun _ => g) (fun _ => g) _).2 trivial trivial one_half_pos.le
      one_half_pos.le (add_halves 1)
  have start : R 0 ≤ N.rankAllOnes (0 : Unit → Label) (Sum.elim (fun _ : Unit => frame g y) (0 : Unit → Label)) :=
    N.rankAllOnes_mono (by simp [z]) (by simp [z])
  have middle : E 0 1 + E 1 (1 / 2) ≤ R (1 / 2) + E 1 1 := by
    convert N.add_le_rank_fromBlocks_add _ _ _ _ _ _ (.of 1) _ <;>
      simp [z, funext_iff, ← Matrix.ext_iff]
  have last : R 1 ≤ E 0 1 + E 2 1 := by
    simpa [R, E, z, N.rank_frame_one] using! N.rank_const_le g (z 1).1 y _
  norm_num [entry, show laplace 0 = exp 0 from laplace_zero 0] at middle last
  have negOne : (-1 : ℝ) • y = -y := neg_one_smul ℝ y
  have negHalf : (-(1 / 2) : ℝ) • y = -((1 / 2 : ℝ) • y) := neg_smul (1 / 2 : ℝ) y
  rw [negOne] at last
  rw [negHalf] at middle
  linarith
theorem le_pairLogVolume_sub {ξ} (variance : siteVariance ξ = 12) {δ : ℝ≥0} (hδ : δ ∈ Ioc 0 1) :
    let M (h) := (N.dilationSlope δ).pairLogVolume (frame g (ξ, 1)) h
    exp (-5) ≤ M 0 - M (-5) := by
  intro M
  let M₁ := (N.dilationSlope 1).pairLogVolume (frame g (ξ, 1))
  have rank : N.rankAllOnes (0 : Unit → Label) (Sum.elim (fun _ : Unit => frame g (ξ, 1)) (0 : Unit → Label)) = M₁ 0 + 1 := by
    simp [M₁, pairLogVolume_dilationSlope, Pi.zero_def, Prod.zero_eq_mk]
  have high : exp 7 + 2 * exp (-4) ≤ M₁ 0 + 1 + 2 * exp (-5) + exp (-5) := by
    convert rank ▸ N.laplace_add_le_rankAllOnes_add g (ξ, 1) (-5) using 2 <;>
      norm_num [laplace, variance, ← exp_add]
  have low : M₁ (-5) ≤ exp 7 + (exp (-5) - 1) := by
    convert N.pairLogVolume_le g (ξ, 1) (-5) (right_mem_Ioc.2 one_pos)
    norm_num [laplace, variance]
  calc exp (-5) ≤ 2 * exp (-4) - 4 * exp (-5) := by
        grw [show (-4 : ℝ) = 1 + -5 by norm_num, exp_add, ← exp_one_gt_d9]
        linarith [exp_pos (-5)]
    _ ≤ M₁ 0 - M₁ (-5) := by linarith
    _ ≤ M 0 - M (-5) := N.pairLogVolume_sub_le_of_small_scale _ (by norm_num) hδ
end Gaussian.GaussianRank
end
end

-- New.WittVanishing.JetDuality.Margins
section
open MetricLattice WittJet
open scoped NNReal
noncomputable section
namespace LocalComparison
structure Margins (p : ℕ) (ι : Type) [Fintype ι] (n : ℕ) where
  nonempty : Nonempty (WittIndex ι n)
  ρ : ℕ
  mul_le_ρ : 2 ^ 113 * (Fintype.card (WittIndex ι n) * n) ≤ ρ
  Δ₀ : ℕ
  le_Δ₀ : 12 * n ≤ Δ₀
  le_p : ρ ^ (10 * Fintype.card (WittIndex ι n)) * (ρ * Δ₀) ≤ p
  a : ℕ
  n_le : n ≤ a
def gridValue (ρ i : ℕ) : ℝ := (2 * i - ρ ^ 2) / 2 ^ 30
theorem abs_gridValue_le {ρ i : ℕ} (le : i ≤ ρ ^ 2) : |gridValue ρ i| ≤ ρ ^ 2 / 2 ^ 30 := by
  rify at le
  rw [gridValue, abs_le]
  constructor <;> linarith [i.cast_nonneg (α := ℝ)]
namespace Margins
variable {p n : ℕ} {ι : Type} [Fintype ι] (S : Margins p ι n)
def Δ : ℕ := p ^ S.a * S.Δ₀
def σ : ℝ≥0 := S.ρ * S.Δ
def N : ℝ := S.σ / 2 ^ 30
def relLowerBound : ℝ := (S.ρ ^ (10 * (Fintype.card (WittIndex ι n))))⁻¹
theorem coe_σ : (S.σ : ℝ) = S.ρ * S.Δ := rfl
theorem pow_dvd_Δ : p ^ S.a ∣ S.Δ := dvd_mul_right ..
theorem σ_eq : S.σ = p ^ S.a * (S.ρ * S.Δ₀ : ℕ) := by simp [σ, Δ, mul_left_comm]
include S
theorem n_pos : 0 < n := S.nonempty.elim (·.2.pos)
theorem one_le_b : (1 : ℝ) ≤ (Fintype.card (WittIndex ι n)) := Nat.one_le_cast.2 (Fintype.card_pos_iff.2 S.nonempty)
theorem one_le_n : (1 : ℝ) ≤ n := Nat.one_le_cast.2 S.n_pos
theorem mul_mul_le_ρ : 2 ^ 58 * ((Fintype.card (WittIndex ι n)) * n : ℝ) ≤ S.ρ := mod_cast
  S.mul_le_ρ.trans' (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right two_pos (by omega)))
theorem le_ρ : (2 ^ 58 : ℝ) ≤ S.ρ := by nlinarith [S.mul_mul_le_ρ, S.one_le_n, S.one_le_b]
theorem relLowerBound_pos : 0 < S.relLowerBound := inv_pos.2 (by positivity [S.le_ρ])
theorem mul_relLowerBound_le : S.ρ * S.relLowerBound ≤ 1 :=
  have := S.nonempty
  mul_inv_le_one_of_le₀ (mod_cast Nat.le_self_pow (by positivity) _) (by positivity)
theorem σ_le : S.σ ≤ S.relLowerBound * p ^ (S.a + 1) := by
  rw [relLowerBound, le_inv_mul_iff₀ (by positivity [S.le_ρ]), σ_eq]
  norm_cast
  grw [mul_left_comm, S.le_p, pow_succ]
theorem a_le_Δ (hp : 1 < p) : S.a ≤ S.Δ :=
  (Nat.lt_pow_self hp).le.trans (Nat.le_mul_of_pos_right _ (by lia [S.le_Δ₀, S.n_pos]))
theorem abs_gridValue_mul_le {i : ℕ} (le : i ≤ S.ρ ^ 2) :
    |gridValue S.ρ i * S.Δ| ≤ S.ρ * S.N := by
  grw [abs_mul, abs_gridValue_le le, Nat.abs_cast, N, coe_σ]
  exact le_of_eq (by ring)
variable [NeZero p]
theorem Δ_pos : (0 : ℝ) < S.Δ := by
  grw [Δ, ← S.le_Δ₀]
  positivity [S.n_pos, NeZero.pos p]
theorem one_le_Δ : (1 : ℝ) ≤ S.Δ := Nat.one_le_cast.2 (Nat.cast_pos.1 S.Δ_pos)
theorem Δ_le_mul : (S.Δ : ℝ) ≤ (Fintype.card (WittIndex ι n)) * S.Δ := le_mul_of_one_le_left S.Δ_pos.le S.one_le_b
theorem card_mul_le (s : Finset (WittIndex ι n)) : (s.card * S.Δ : ℝ) ≤ (Fintype.card (WittIndex ι n)) * S.Δ :=
  mul_le_mul_of_nonneg_right (mod_cast s.card_le_univ) S.Δ_pos.le
theorem σ_pos : (0 : ℝ) < S.σ := S.coe_σ ▸ mul_pos (by linarith [S.le_ρ]) S.Δ_pos
theorem σ_ne_zero : S.σ ≠ 0 := NNReal.coe_ne_zero.1 S.σ_pos.ne'
theorem N_pos : 0 < S.N := div_pos S.σ_pos (by positivity)
theorem Δ_le_N : S.Δ ≤ S.N := by
  rw [N, coe_σ]
  nlinarith [S.le_ρ, S.Δ_pos]
theorem mul_add_le_pow_div_two : S.ρ * S.N + S.N ≤ p ^ (S.a + 1) / 2 :=
  calc S.ρ * S.N + S.N
    _ ≤ S.ρ * S.σ / 2 := by
        rw [N]
        nlinarith [S.le_ρ, S.σ_pos]
    _ ≤ p ^ (S.a + 1) / 2 := by grw [S.σ_le, ← mul_assoc, S.mul_relLowerBound_le, one_mul]
theorem val_iSup_step_le {L : Type*} [CompleteMetricLattice L]
    {y : WittIndex ι n → RealFiltration L}
    (short : ∀ β, ‖y β‖ ^ 2 ≤ n * S.σ ^ 2) :
    val (⨆ β, (y β).step (p ^ (S.a + 1) / 2)) ≤ S.relLowerBound := by
  have σ_pos := S.σ_pos
  have v_pos := S.relLowerBound_pos
  have p_pos := NeZero.pos p
  set v := S.relLowerBound
  have mul_le : 4 * ((Fintype.card (WittIndex ι n)) * n : ℝ) ≤ S.ρ := by linarith [S.mul_mul_le_ρ, S.le_ρ]
  calc _ ≤ (∑ β, ‖y β‖ ^ 2) / (p ^ (S.a + 1) / 2) ^ 2 :=
        RealFiltration.val_iSup_step_le (by positivity)
    _ ≤ (Fintype.card (WittIndex ι n)) * (n * (v * p ^ (S.a + 1)) ^ 2) / (p ^ (S.a + 1) / 2) ^ 2 := by
        grw [short, S.σ_le, Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
    _ = 4 * ((Fintype.card (WittIndex ι n)) * n) * v * v := by field
    _ ≤ S.ρ * v * v := by grw [mul_le]
    _ ≤ v := by grw [S.mul_relLowerBound_le, one_mul]
end Margins
end LocalComparison
end
end
