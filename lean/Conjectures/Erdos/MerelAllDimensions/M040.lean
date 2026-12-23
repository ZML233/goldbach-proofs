import Mathlib
import Conjectures.Erdos.MerelAllDimensions.M039

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Anthropic, PBC
Adapted for the uniform torsion theorem from lsernau/abc-lean
at 6b1a33c1a32933e35fb9584b09ac00f74f4eea16, from Alpöge et al.
Files grouped, scopes adjusted and automation replaced by ordinary proofs.
See the root file for credits and notices.
-/

-- New.Model.Gaussian.LogVolume.Realization
section
open ValuedModule Matrix PlaceModule MetricLattice Discrete PartitionProfile
noncomputable section
namespace Gaussian.ConvexLogVolume
variable {O ρ κ : Type} [CommRing O] [Fintype ρ] [Fintype κ] (f : ConvexLogVolume O)
local instance : SMulCommClass (Multiplicative ℝ) Symmetry Label := ⟨fun _ _ _ => rfl⟩
local instance : MulAction (Multiplicative ℝ × Symmetry) Label := .prodOfSMulCommClass ..
theorem apply_smul (g : Multiplicative ℝ × Symmetry) {ρ κ} [Fintype ρ] [Fintype κ]
    {v : Matrix ρ κ O} (onto : v.mulVec.Surjective) (p) :
    f.vol v ((g • ·) ∘ p) = f.vol v p + Fintype.card ρ * g.1.toAdd := by
  rw [← f.invariant g.2 onto p, ← f.raise onto]
  rfl
def labelAction :
    Multiplicative ℝ × Symmetry →* f.premodule.completion.Hom f.premodule.completion :=
  (f.exists_action _ f.apply_smul).choose
theorem labelAction_lattice (c : ℝ) (g p) :
    (f.labelAction (.ofAdd c, g)).app (f.lattice p) = f.lattice (c +ᵥ g • p) :=
  (f.exists_action _ f.apply_smul).choose_spec (.ofAdd c, g) p
def placeModule : PlaceModule O where
  toValuedModule := f.premodule.completion
  base := f.lattice (0, 0)
  twist := {
    toFun s := f.labelAction (.ofAdd (-s : ℝ), 1)
    map_zero_eq_one' := by simp [← Prod.one_eq_mk]
    map_add_eq_mul' s t := by simp [← map_mul, mul_comm] }
  twist_base_le := (f.labelAction_lattice (-(1 : ℤ)) 1 _).trans_le
    (f.lattice_mono ⟨one_smul .., by simp [Label.vadd_def]⟩)
  val_base_pow s ι _ := by
    classical
    let g := f.labelAction (.ofAdd (-s : ℝ), 1)
    calc val ((g.app (f.lattice (0, 0))).pow ι)
      _ = val (Sub.box (f.lattice ∘ fun _ : ι => (0, -s))) := by
          rw [labelAction_lattice, one_smul, Label.vadd_def, zero_add]
          rfl
      _ = _ := (f.val_box _).trans (by simp [f.one, mul_comm])
def lattice (p : Label) : f.placeModule.Sub Unit := f.toLogVolume.lattice p
theorem twist_lattice (s : ℤ) (p) :
    (f.placeModule.twist s).app (f.lattice p) = f.lattice (p.1, p.2 - s) := by
  simpa [sub_eq_add_neg] using! f.labelAction_lattice (-s) 1 p
theorem ball_eq_lattice (φ : ℤ) : f.placeModule.ball φ Unit = f.lattice (0, -φ) := by
  simpa [ball, Sub.pow_unit] using! f.twist_lattice φ (0, 0)
def action : Symmetry →* f.placeModule.symmetries :=
  (f.labelAction.comp (.inr ..)).codRestrict _ fun g =>
    ⟨by simpa using! f.labelAction_lattice 0 g (0, 0),
      fun s => ((MonoidHom.commute_inl_inr (.ofAdd (-s : ℝ)) g).map f.labelAction).symm⟩
theorem action_lattice (g p) : (f.action g).1.app (f.lattice p) = f.lattice (g • p) := by
  simpa using! f.labelAction_lattice 0 g p
theorem val_box (q : ρ → _) : val (Sub.box (f.lattice ∘ q)) = ∑ j, (q j).2 := by
  classical exact (f.toLogVolume.val_box q).trans (f.one q)
theorem val_bordered [DecidableEq ρ] (v : Matrix ρ κ O) (p : κ → _) (q) :
    val ((Sub.box (f.lattice ∘ p)).mapSup v (.box (f.lattice ∘ q))) =
      f.vol v.bordered (Sum.elim p q) := f.val_mapSup_box q v p
theorem lattice_mono (x) : Monotone (f.lattice ⟨x, ·⟩) := fun _ _ le =>
  f.toLogVolume.lattice_mono ⟨rfl, le⟩
theorem val_lattice_sup_ball (p) (φ : ℤ) :
    val (f.lattice p ⊔ f.placeModule.ball φ Unit) = f.pairLogVolume p (-φ) := by
  simpa [f.ball_eq_lattice] using!
    f.val_bordered (1 : Matrix Unit Unit O) (fun _ => p) fun _ => (0, -φ)
theorem val_lattice (p) : val (f.lattice p) = p.2 := by
  simpa using f.val_box fun _ : Unit => p
theorem continuous_lattice (x) : Continuous (f.lattice ⟨x, ·⟩) := by
  rw [continuous_iff_continuous_dist]
  simp only [dist_eq, ← (f.lattice_mono x).map_inf, ← (f.lattice_mono x).map_sup, val_lattice]
  fun_prop
theorem conditions_ball [DecidableEq ρ] (v : Matrix ρ κ O) (q) :
    (f.placeModule.ball 0 κ).conditions v (.box (f.lattice ∘ q)) =
      f.vol v.bordered (Sum.elim 0 q) - ∑ j, (q j).2 := by
  rw [Sub.conditions, val_box, ← f.val_bordered, ball_eq_box, ball_eq_lattice]
  simp [Function.comp_def, Prod.zero_eq_mk]
theorem conditions_inf_box [DecidableEq κ] (X : f.placeModule.Sub κ) (v : Matrix ρ κ O) (p q) :
    (X ⊓ .box (f.lattice ∘ p)).conditions v (.box fun j => f.lattice (q j)) =
      X.conditions (fromRows 1 v) (.box (f.lattice ∘ Sum.elim p q)) -
        X.conditions 1 (.box (f.lattice ∘ p)) := by
  rw [Sub.box_sum (f.lattice ∘ Sum.elim p q), Sub.conditions_fromRows, Sub.infComap_one]
  exact (add_sub_cancel_left ..).symm
section Frame
variable (g : LocalPerm)
theorem convexOn_val_mapSup (v : Matrix ρ κ O) (e : κ → Fin 4) (e' : ρ → Fin 4) :
    ConvexOn ℝ .univ fun a => val ((Sub.box (f.lattice ∘ frame g ∘ a ∘ e)).mapSup v
      (.box (f.lattice ∘ frame g ∘ a ∘ e'))) := by
  classical
  simpa only [f.val_bordered, ← Sum.comp_elim] using!
    (f.convexOn v.bordered_mulVec_surjective fun _ => g).comp_linearMap
      (.funLeft _ _ (Sum.elim e e'))
set_option maxHeartbeats 800000 in
theorem sup_inf_sup_le_of_mem_segment (b) {p q r} (mem : r ∈ segment ℝ p q) :
    ((lattice f (frame g b)) ⊔ (lattice f (frame g p))) ⊓ ((lattice f (frame g b)) ⊔ (lattice f (frame g q))) ≤ (lattice f (frame g b)) ⊔ (lattice f (frame g r)) := by
  suffices convex : ConvexOn ℝ .univ fun a : Fin 4 → (Site →₀ ℝ) × ℝ =>
      val ((lattice f (frame g (a 0))) ⊔ (lattice f (frame g (a 1))) ⊔ ((lattice f (frame g (a 2))) ⊔ (lattice f (frame g (a 3))))) from
    sup_inf_sup_le_of_convexOn (u := fun a => lattice f (frame g a))
      (h := LinearMap.snd ℝ (Site →₀ ℝ) ℝ) (fun a => f.val_lattice (frame g a)) convex b mem
  let v : Matrix Unit (Fin 3) O := of 1
  let P (a : Fin 4 → _) := Sub.box (f.lattice ∘ frame g ∘ a ∘ .succ)
  have column (i) : replicateCol Unit (v · i) = 1 := Matrix.ext (by simp [v])
  have join (a) : (lattice f (frame g (a 0))) ⊔ (lattice f (frame g (a 1))) ⊔ ((lattice f (frame g (a 2))) ⊔ (lattice f (frame g (a 3)))) = (P a).mapSup v (lattice f (frame g (a 0))) := by
    refine eq_of_forall_ge_iff fun _ => ?_
    simp [P, Sub.mapSup_le_iff, Sub.mem_box_hom, column, Sub.one_mem_hom_iff_le,
      Fin.forall_fin_succ]
    tauto
  simpa only [join, P, Sub.box_unit] using! f.convexOn_val_mapSup g v .succ 0
set_option maxHeartbeats 800000 in
theorem inf_le_inf_sup_inf_of_mem_segment (b) {p q r} (mem : r ∈ segment ℝ p q) :
    (lattice f (frame g b)) ⊓ (lattice f (frame g r)) ≤ (lattice f (frame g b)) ⊓ (lattice f (frame g p)) ⊔ (lattice f (frame g b)) ⊓ (lattice f (frame g q)) := by
  suffices concave : ConcaveOn ℝ .univ fun a : Fin 4 → (Site →₀ ℝ) × ℝ =>
      val ((lattice f (frame g (a 0))) ⊓ (lattice f (frame g (a 1))) ⊓ ((lattice f (frame g (a 2))) ⊓ (lattice f (frame g (a 3))))) from
    inf_le_inf_sup_inf_of_concaveOn (u := fun a => lattice f (frame g a))
      (h := LinearMap.snd ℝ (Site →₀ ℝ) ℝ) (fun a => f.val_lattice (frame g a)) concave b
      mem
  let v : Matrix (Fin 3) Unit O := selectionMatrix O default
  let P (a : Fin 4 → _) := Sub.box (f.lattice ∘ frame g ∘ a ∘ .succ)
  have meet (a) : (lattice f (frame g (a 0))) ⊓ (lattice f (frame g (a 1))) ⊓ ((lattice f (frame g (a 2))) ⊓ (lattice f (frame g (a 3)))) = (lattice f (frame g (a 0))).infComap v (P a) :=
    Sub.ext fun x => by simpa [v, P, Fin.forall_fin_succ] using! and_assoc
  let shifts : (Fin 4 → (Site →₀ ℝ) × ℝ) →ₗ[ℝ] ℝ := ∑ i, .snd .. ∘ₗ .proj i
  have modular (a) : val ((lattice f (frame g (a 0))).infComap v (P a)) = shifts a - val ((lattice f (frame g (a 0))).mapSup v (P a)) := by
    simpa [shifts, P, f.val_box, f.val_lattice, Fin.sum_univ_succ] using!
      eq_sub_of_add_eq' (val_mapSup_add_val_infComap (lattice f (frame g (a 0))) v (P a))
  have convex : ConvexOn ℝ .univ fun a => val ((lattice f (frame g (a 0))).mapSup v (P a)) := by
    simpa only [Sub.box_unit] using! f.convexOn_val_mapSup g v 0 .succ
  simpa only [meet, modular] using! (shifts.concaveOn convex_univ).sub convex
end Frame
theorem smul_mem_hom {a} {e : ℕ} (order : f.HasOrderGE a e) :
    a • 1 ∈ (f.placeModule.ball 0 Unit).hom (f.placeModule.ball e Unit) := by
  refine (Sub.mapSup_le_iff.1 (eq_of_le_of_val_le (Sub.right_le_mapSup ..) ?_).ge).1
  simpa [f.one, ← f.val_bordered, f.ball_eq_lattice, f.val_lattice] using! order.le
end Gaussian.ConvexLogVolume
end
end

-- New.Model.Gaussian.Model.Steps
section
open ValuedModule RankModule PlaceModule MetricLattice Filter Topology Discrete
open scoped NNReal
noncomputable section
section
namespace Gaussian.ConvexLogVolume
end Gaussian.ConvexLogVolume
open Gaussian Gaussian.ConvexLogVolume
variable {O ρ κ : Type} [CommRing O] [Fintype ρ] [Fintype κ] (J : ConvexLogVolume O)
def Gaussian.ConvexLogVolume.layers (p : Label) (n : ℕ) : J.placeModule.Sub Unit := layer 0 n ((lattice J) p)
theorem Gaussian.ConvexLogVolume.layer_mem_uIcc (g n) {a b c} (mem : c ∈ segment ℝ a b) :
    J.layers (frame g c) n ∈ Set.uIcc (J.layers (frame g a) n) (J.layers (frame g b) n) := by
  let W (a) := (lattice J) (frame g a)
  have meet : (W a ⊔ (PlaceModule.ball (placeModule J)) n Unit) ⊓ (W b ⊔ (PlaceModule.ball (placeModule J)) n Unit) ≤ W c ⊔ (PlaceModule.ball (placeModule J)) n Unit := by
    simpa only [frame_zero, ball_eq_lattice, Int.cast_natCast, sup_comm] using
      J.sup_inf_sup_le_of_mem_segment g (0, -n) mem
  have join : (PlaceModule.ball (placeModule J)) 0 Unit ⊓ W c ≤ (PlaceModule.ball (placeModule J)) 0 Unit ⊓ W a ⊔ (PlaceModule.ball (placeModule J)) 0 Unit ⊓ W b := by
    simpa only [frame_zero, ball_eq_lattice, Int.cast_zero] using
      J.inf_le_inf_sup_inf_of_mem_segment g (0, -0) mem
  have modular (p) : J.layers p n = (PlaceModule.ball (placeModule J)) 0 Unit ⊓ ((lattice J) p ⊔ (PlaceModule.ball (placeModule J)) n Unit) := by simp [layers, layer_eq]
  have sum (p) : J.layers p n = (PlaceModule.ball (placeModule J)) 0 Unit ⊓ (lattice J) p ⊔ (PlaceModule.ball (placeModule J)) n Unit := by simp [layers, layer]
  constructor
  · simpa only [modular, ← inf_inf_distrib_left] using inf_le_inf_left _ meet
  · simpa only [sum, ← sup_sup_distrib_right] using sup_le_sup_right join _
theorem Gaussian.ConvexLogVolume.layers_zero (n : ℕ) : J.layers 0 n = (PlaceModule.ball (placeModule J)) 0 Unit := by
  simpa [J.ball_eq_lattice, Prod.zero_eq_mk] using!
    layer_ball (P := J.placeModule) (ι := Unit) 0 n 0
theorem Gaussian.ConvexLogVolume.monotone_layers (x) : Monotone (J.layers ⟨x, ·⟩) :=
  fun _ _ le _ => (isLax_layer ..).monotone (J.lattice_mono x le)
set_option maxHeartbeats 800000 in
theorem Gaussian.ConvexLogVolume.antitone_layers (p) : Antitone fun t : ℝ≥0 => J.layers (t • p) := fun s t le n => by
  obtain ⟨g, a, rfl⟩ := exists_frame p
  let V (a) := J.layers (frame g a) n
  suffices V (t • a) ≤ V (s • a) by simpa only [V, frame_smul]
  have mem : (s : ℝ) • a ∈ segment ℝ 0 ((t : ℝ) • a) := by
    have hst : (s : ℝ) ≤ t := le
    rcases t.2.eq_or_lt with h | h
    · have hs := s.2.antisymm (hst.trans_eq h.symm)
      refine ⟨1, 0, zero_le_one, le_rfl, add_zero _, ?_⟩
      rw [one_smul, zero_smul, add_zero]
      exact (zero_smul ℝ a).symm.trans (congrArg (fun r : ℝ => r • a) hs)
    refine ⟨1 - (s : ℝ) / t, (s : ℝ) / t, sub_nonneg.2 ((div_le_one h).2 hst),
      div_nonneg s.2 t.2, sub_add_cancel .., ?_⟩
    rw [smul_zero, zero_add, smul_smul]
    exact congrArg (fun r : ℝ => r • a) (div_mul_cancel₀ (s : ℝ) h.ne')
  have top : V 0 = (PlaceModule.ball (placeModule J)) 0 Unit := by
    simpa only [V, Prod.zero_eq_mk, frame_zero] using J.layers_zero n
  calc V (t • a)
    _ ≤ V 0 ⊓ V (t • a) := le_inf ((layer_mem_Icc ..).2.trans top.ge) le_rfl
    _ ≤ V (s • a) := (J.layer_mem_uIcc g n mem).1
def Gaussian.ConvexLogVolume.stepLattice (p : Label) : ℕ → J.placeModule.Sub Unit :=
  limUnder atTop fun t : ℝ≥0 => J.layers (t • p)
variable {n : ℕ}
theorem Gaussian.ConvexLogVolume.tendsto_layers (p) :
    Tendsto (fun t : ℝ≥0 => J.layers (t • p)) atTop (𝓝 (J.stepLattice p)) :=
  tendsto_nhds_limUnder
    (exists_tendsto_of_mem_Icc (.inr (J.antitone_layers p)) fun _ _ => layer_mem_Icc ..)
theorem Gaussian.ConvexLogVolume.stepLattice_smul {c : ℝ≥0} (hc : c ≠ 0) (p) :
    J.stepLattice (c • p) = J.stepLattice p := Tendsto.limUnder_eq <| by
  simpa only [smul_smul, mul_comm c] using!
    (J.tendsto_layers p).comp (tendsto_id.const_mul_atTop hc.bot_lt)
theorem Gaussian.ConvexLogVolume.stepLattice_le (p) (t : ℝ≥0) : J.stepLattice p ≤ J.layers (t • p) :=
  (J.antitone_layers p).le_of_tendsto (J.tendsto_layers p) t
theorem Gaussian.ConvexLogVolume.le_stepLattice {S x α} (le : ∀ β > α, S ≤ J.stepLattice (x, β)) :
    S ≤ J.stepLattice (x, α) := by
  refine ge_of_tendsto' (J.tendsto_layers _) fun t n => ?_
  have lattice : Continuous fun β => (lattice J) (t • (x, β)) :=
    (J.continuous_lattice (t • x)).comp (continuous_const_mul (t : ℝ))
  have limit : ContinuousWithinAt (fun β => J.layers (t • (x, β)) n) (Set.Ioi α) α :=
    ((continuous_layer 0 n).comp lattice).continuousWithinAt
  exact ge_of_tendsto limit
    (eventually_nhdsWithin_of_forall fun β lt => (le β lt).trans (J.stepLattice_le _ t) n)
set_option maxHeartbeats 800000 in
theorem Gaussian.ConvexLogVolume.stepLattice_add_mem_uIcc (g a b n) : J.stepLattice (frame g (a + b)) n ∈
    Set.uIcc (J.stepLattice (frame g a) n) (J.stepLattice (frame g b) n) := by
  rw [← J.stepLattice_smul (c := 2⁻¹) (by simp) (frame g (a + b))]
  have between (t : ℝ≥0) : J.layers (t • (2⁻¹ : ℝ≥0) • frame g (a + b)) n ∈
      Set.uIcc (J.layers (t • frame g a) n) (J.layers (t • frame g b) n) := by
    simp only [← frame_smul]
    refine J.layer_mem_uIcc g n ⟨(2 : ℝ)⁻¹, (2 : ℝ)⁻¹, by norm_num, by norm_num, by norm_num, ?_⟩
    simp [NNReal.smul_def, smul_add, smul_comm (t : ℝ)]
  have limit (p) := (J.tendsto_layers p).apply_nhds n
  constructor
  · exact le_of_tendsto_of_tendsto' ((limit _).inf_nhds (limit _)) (limit _) fun t => (between t).1
  · exact le_of_tendsto_of_tendsto' (limit _) ((limit _).sup_nhds (limit _)) fun t => (between t).2
theorem Gaussian.ConvexLogVolume.isRay_stepLattice (p : Label) : IsRay (J.stepLattice p) := fun (s, l) => by
  obtain ⟨x, α⟩ := p
  let V (β) := J.stepLattice (x, β)
  have step (β) : Tendsto (fun t : ℝ≥0 => J.layers (t • x, t * β)) atTop (𝓝 (V β)) :=
    J.tendsto_layers (x, β)
  have raised (y γ) : depthShift (s, l) (J.layers (y, γ)) = J.layers (y, γ + s) := by
    funext n
    rw [depthShift, layers, layer_layer _ le_self_add]
    simp [layers, layer, twist_lattice]
  have limit :
      Tendsto (fun t : ℝ≥0 => J.layers (t • x, t * α + s)) atTop (𝓝 (depthShift (s, l) (V α))) :=
    (((continuous_depthShift _).tendsto _).comp (step α)).congr fun _ => raised ..
  have lower : V α ≤ depthShift (s, l) (V α) := le_of_tendsto_of_tendsto' (step α) limit
    fun t => J.monotone_layers _ (le_add_of_nonneg_right s.cast_nonneg)
  have upper (β) (lt : β > α) : depthShift (s, l) (V α) ≤ V β := by
    have gap : Tendsto (fun t : ℝ≥0 => t * (β - α)) atTop atTop :=
      (NNReal.tendsto_coe_atTop.2 tendsto_id).atTop_mul_const (sub_pos.2 lt)
    exact le_of_tendsto_of_tendsto limit (step β) <|
      (gap.eventually_ge_atTop s).mono fun t far => J.monotone_layers _ (by linarith)
  exact (J.le_stepLattice upper).antisymm lower
def Gaussian.ConvexLogVolume.step (p : Label) : J.placeModule.genericFibre.Sub Unit :=
  ⟨_, J.isRay_stepLattice p⟩
theorem Gaussian.ConvexLogVolume.monotone_step (x) : Monotone (J.step ⟨x, ·⟩) := fun _ _ le => ray_le_iff.2 <|
  le_of_tendsto_of_tendsto' (J.tendsto_layers _) (J.tendsto_layers _) fun t =>
    J.monotone_layers _ (smul_le_smul_of_nonneg_left le t.2)
set_option maxHeartbeats 900000 in
theorem Gaussian.ConvexLogVolume.le_step {S x α} (le : ∀ β > α, S ≤ J.step (x, β)) : S ≤ J.step (x, α) :=
  by
    refine (ray_le_iff (P := J.placeModule) (A := S) (A' := J.step (x, α))).2 ?_
    refine J.le_stepLattice (S := S.1) (x := x) (α := α) ?_
    intro β lt
    exact (ray_le_iff (P := J.placeModule) (A := S) (A' := J.step (x, β))).1 (le β lt)
theorem Gaussian.ConvexLogVolume.step_smul (g : PartitionProfile.Symmetry) (p : Label) :
    J.step (g • p) = (J.placeModule.rayAction (J.action g)).app (J.step p) := by
  let a := (J.action g).1
  have moves (t : ℝ≥0) : a.app ∘ J.layers (t • p) = J.layers (t • g • p) := by
    simp [funext_iff, a, layers, app_layer, action_lattice, smul_comm g]
  have limit : Tendsto (fun t : ℝ≥0 => a.app ∘ J.layers (t • p)) atTop
      (𝓝 (a.app ∘ J.stepLattice p)) :=
    ((Pi.continuous_postcomp a.continuous_app).tendsto _).comp (J.tendsto_layers p)
  exact Subtype.ext (limit.congr moves).limUnder_eq
theorem Gaussian.ConvexLogVolume.step_add_mem_uIcc (g a b) :
    J.step (frame g (a + b)) ∈ Set.uIcc (J.step (frame g a)) (J.step (frame g b)) :=
  Set.mem_uIcc_of_apply ray_le_iff.symm (forall_and.1 (J.stepLattice_add_mem_uIcc g a b))
theorem Gaussian.ConvexLogVolume.one_le_dim_step_add_dim_step (g a) :
    1 ≤ dim (J.step (frame g a)) + dim (J.step (frame g (-a))) := by
  have whole : ⊤ ≤ J.step 0 := ray_le_iff.2 <| ge_of_tendsto' (J.tendsto_layers 0)
    fun t n => by simpa using! (J.layers_zero n).ge
  have spans : J.step 0 ≤ J.step (frame g a) ⊔ J.step (frame g (-a)) := by
    simpa using (J.step_add_mem_uIcc g a (-a)).2
  simpa using
    (val_mono (whole.trans spans)).trans (CompleteMetricLattice.val_sup_le ..)
theorem Gaussian.ConvexLogVolume.dim_step_le (x β) : dim (J.step (x, β)) ≤ J.pairLogVolume (x, β + 1) 0 := by
  let S := (lattice J) (x, β) ⊔ (PlaceModule.ball (placeModule J)) 1 Unit
  have below : J.stepLattice (x, β) 1 ≤ S := by
    simpa using (J.stepLattice_le _ 1 1).trans (sup_le_sup_right inf_le_right _)
  calc val (J.stepLattice (x, β) 1) + Fintype.card Unit
    _ ≤ val ((J.placeModule.twist (-1)).app S) := by simpa [val_twist] using val_mono below
    _ = val ((lattice J) (x, β + 1) ⊔ (PlaceModule.ball (placeModule J)) 0 Unit) := by simp [S, Hom.app_sup, twist_ball, twist_lattice]
    _ = _ := by simp [val_lattice_sup_ball]
theorem Gaussian.ConvexLogVolume.pairLogVolume_sub_le (p) (n : ℕ) :
    J.pairLogVolume p 0 - J.pairLogVolume p (-n) ≤ n * (1 - dim (J.step p)) := by
  have le := calc n * (dim (J.step p) - 1)
    _ = val (J.stepLattice p n) := by simpa using! (val_ray (J.step p) n).symm
    _ ≤ val (J.layers p n) := by simpa using val_mono (J.stepLattice_le p 1 n)
    _ = J.pairLogVolume p (-n) - J.pairLogVolume p 0 := by
      simp [layers, val_layer, val_lattice_sup_ball]
  linarith
variable (v : Matrix ρ κ O) (p : κ → Label)
theorem Gaussian.ConvexLogVolume.tendsto_conditions {D : J.placeModule.Sub ρ} (deep : (PlaceModule.ball (placeModule J)) n ρ ≤ D) :
    Tendsto (fun t : ℝ≥0 => ((PlaceModule.ball (placeModule J)) 0 κ ⊓ .box ((lattice J) ∘ (t • p))).conditions v D) atTop
      (𝓝 (((Sub.box fun i => J.step (p i)).1 n).conditions v D)) := by
  have box : (Sub.box fun i => J.step (p i)).1 n = .box fun i => J.stepLattice (p i) n :=
    (isLax_ray n).map_box _
  have box' (q : κ → Label) : layer 0 n (.box ((lattice J) ∘ q)) = .box fun i => J.layers (q i) n :=
    (isLax_layer ..).map_box _
  have limit : Tendsto (fun t : ℝ≥0 => Sub.box fun i => J.layers (t • p i) n) atTop
      (𝓝 (.box fun i => J.stepLattice (p i) n)) :=
    (continuous_box.tendsto _).comp (tendsto_pi_nhds.2 fun _ => (J.tendsto_layers _).apply_nhds n)
  have continuous : Continuous fun X : J.placeModule.Sub κ => X.conditions v D := by
    unfold Sub.conditions
    exact (continuous_val.comp ((ValuedModule.continuous_mapSup
      (M := J.placeModule.toValuedModule) v).comp
      (continuous_id.prodMk continuous_const))).sub continuous_const
  have same (X) : (layer 0 n X).conditions v D = ((PlaceModule.ball (placeModule J)) 0 κ ⊓ X).conditions v D := by
    simp [layer, Sub.conditions, sup_ball_mapSup _ _ deep]
  simpa only [← same, box, box'] using! (continuous.tendsto _).comp limit
theorem Gaussian.GaussianLogVolume.conditions_ball_smul (J : GaussianLogVolume O) {c : ℝ≥0}
    (pos : 0 < c) (q : ρ → Label) :
    (J.placeModule.ball 0 κ).conditions v (.box (J.lattice ∘ (c • q))) =
      c * (J.placeModule.ball 0 κ).conditions v (.box (J.lattice ∘ q)) := by
  classical
  have labels : Sum.elim (0 : κ → Label) (c • q) = c • Sum.elim (0 : κ → Label) q := by
    simp [funext_iff]
  simp [conditions_ball, labels, J.homogeneous v.bordered_mulVec_surjective c pos, mul_sub,
    Finset.mul_sum, NNReal.smul_def]
theorem Gaussian.GaussianLogVolume.conditions_mul_depth
    (J : GaussianLogVolume O) {m : ℕ} (ne : m ≠ 0) (n : ℕ) :
    ((Sub.box fun i => J.step (p i)).1 (m * n)).conditions v (J.placeModule.ball (m * n : ℕ) ρ) =
      m * ((Sub.box fun i => J.step (p i)).1 n).conditions v (J.placeModule.ball n ρ) := by
  classical
  let count (n : ℕ) (t : ℝ≥0) :=
    (J.placeModule.ball 0 κ ⊓ .box (J.lattice ∘ (t • p))).conditions v (J.placeModule.ball n ρ)
  have limit (n : ℕ) : Tendsto (count n) atTop
      (𝓝 (((Sub.box fun i => J.step (p i)).1 n).conditions v (J.placeModule.ball n ρ))) :=
    J.tendsto_conditions v p le_rfl
  have pos : (0 : ℝ≥0) < m := by positivity
  have labels (t : ℝ≥0) : Sum.elim ((m * t) • p) (fun _ : ρ => (0, -(m * n : ℕ))) =
      (m : ℝ≥0) • Sum.elim (t • p) fun _ => (0, -n) := by
    simp [funext_iff, mul_smul, NNReal.smul_def]
  have scale (t) : m * count n t = count (m * n) (m * t) := by
    simp only [count, ball_eq_box (ι := ρ), ball_eq_lattice, Int.cast_natCast, conditions_inf_box,
      labels]
    simp [mul_smul, J.conditions_ball_smul _ pos, mul_sub]
  exact tendsto_nhds_unique ((limit _).comp (tendsto_id.const_mul_atTop pos))
    (((limit n).const_mul _).congr scale)
theorem Gaussian.GaussianLogVolume.conditions_eq_mul (J : GaussianLogVolume O) (n : ℕ) :
    ((Sub.box fun i => J.step (p i)).1 n).conditions v (J.placeModule.ball n ρ) =
      n * dim ((Sub.box fun i => J.step (p i)).map v) := by
  let A := Sub.box fun i => J.step (p i)
  let count (m : ℕ) := (A.1 m).conditions v (J.placeModule.ball m ρ)
  have linear {m : ℕ} (ne : m ≠ 0) : count m = m * count 1 := by
    simpa only [mul_one] using J.conditions_mul_depth v p ne 1
  have rate : Tendsto (fun m => count m / m) atTop (𝓝 (count 1)) := by
    refine tendsto_nhds_of_eventually_eq ?_
    filter_upwards [eventually_ne_atTop 0] with m ne
    simp [linear ne, ne]
  have dimension : count 1 = dim (A.map v) := tendsto_nhds_unique rate (tendsto_conditions_div A v)
  obtain rfl | ne := eq_or_ne n 0
  ·
    simpa [two_mul] using J.conditions_mul_depth v p two_ne_zero 0
  · exact (linear ne).trans (congrArg _ dimension)
end
end
end

-- New.Model.Gaussian.Model.OfLogVolume
section
open ValuedModule RankModule MetricLattice Discrete
open scoped NNReal CatZeroCone
noncomputable section
namespace Gaussian.GaussianLogVolume
open RealFiltration
variable {K ρ κ : Type} [Field K] [Fintype ρ] [Fintype κ]
  (J : GaussianLogVolume K) (x : PartitionProfile) (g : LocalPerm) (ξ : Site →₀ ℝ)
def definableClosure : J.placeModule.genericFibre.Subquotient 1 where
  carrier _ _ := closure {A | IsDefinableFrom (Set.range J.step) A}
  isClosed _ _ := isClosed_closure
  mapSup_infComap_mem t _ hA _ hB :=
    ⟨map_mem_closure₂ (f := (·.mapSup t ·)) (ValuedModule.continuous_mapSup t) hA hB fun _ h _ => h.mapSup t,
      map_mem_closure₂ (f := (·.infComap t ·)) (ValuedModule.continuous_infComap t) hA hB fun _ h _ => h.infComap t⟩
  boundedOrder _ _ := Subtype.boundedOrder (subset_closure .bot) (subset_closure .top)
  val_top _ _ := show dim ⊤ - dim ⊥ = _ by simp [dim_top, dim_bot]
def toRays : ((Subquotient.rankModule (definableClosure J) (Ideal.Quotient.mk _))).Hom J.placeModule.genericFibre where
  app := Subtype.val
  app_infComap _ _ _ := Subquotient.coe_infComap rfl
  val_sub A A' := by simpa using! (Subquotient.val_sub A A').symm
def stepInClosure (p : Label) : ((Subquotient.rankModule (definableClosure J) (Ideal.Quotient.mk _))).Sub Unit :=
  ⟨J.step p, subset_closure (.of_mem ⟨p, rfl⟩)⟩
theorem dim_stepInClosure (p) : dim (J.stepInClosure p) = dim (J.step p) :=
  (J.toRays.dim_app _).symm
theorem tail_le (b : ℝ) :
    tail (J.stepInClosure ⟨g • .ofCoeffs ξ, -·⟩) b ≤ Real.exp (siteVariance ξ / 2 + 1 - |b|) := by
  have upper (ξ β) := calc dim (J.stepInClosure (frame g (ξ, β)))
    _ ≤ J.pairLogVolume (frame g (ξ, β + 1)) 0 :=
      (J.dim_stepInClosure _).trans_le (J.dim_step_le ..)
    _ ≤ laplace (ξ, β + 1) := J.pairLogVolume_zero_le ..
    _ = Real.exp (siteVariance ξ / 2 + 1 + β) := congrArg Real.exp (by ring)
  rw [tail_eq]
  split_ifs with nonpos
  ·
    calc _ = 1 - dim (J.stepInClosure (frame g (ξ, -b))) := by simp [frame]
      _ ≤ dim (J.stepInClosure (frame g (-ξ, b))) := by
          simpa [dim_stepInClosure, add_comm] using J.one_le_dim_step_add_dim_step g (ξ, -b)
      _ ≤ _ := by simpa [abs_of_nonpos nonpos] using upper (-ξ) b
  · rw [abs_of_pos (not_le.1 nonpos)]
    exact upper ξ (-b)
set_option maxHeartbeats 900000 in
theorem le_stepInClosure (a : ℝ)
    (S : (Subquotient.rankModule (definableClosure J) (Ideal.Quotient.mk _)).Sub Unit)
    (le : ∀ b : ℝ, b < a → S ≤ J.stepInClosure (x, -b)) :
    S ≤ J.stepInClosure (x, -a) := by
  refine (Subquotient.coe_le_coe (A := S) (A' := J.stepInClosure (x, -a))).1 ?_
  refine J.le_step (S := S.1) (x := x) (α := -a) ?_
  refine neg_surjective.forall.2 ?_
  intro b lt
  exact (Subquotient.coe_le_coe (A := S) (A' := J.stepInClosure (x, -b))).2
    (le b (neg_lt_neg_iff.1 lt))
set_option maxHeartbeats 900000 in
def filtration : ((Subquotient.rankModule (definableClosure J) (Ideal.Quotient.mk _))).Filtration :=
  have compare (U V : (Subquotient.rankModule (definableClosure J) (Ideal.Quotient.mk _)).Sub Unit) :
      U.1 ≤ V.1 ↔ U ≤ V := Subquotient.coe_le_coe
  have antitone : Antitone (J.stepInClosure ⟨x, -·⟩) := fun a b le =>
    (compare _ _).1 (J.monotone_step x (neg_le_neg le))
  { step := (J.stepInClosure ⟨x, -·⟩)
    antitone_step := antitone
    continuousWithinAt_step a := by
      apply antitone.continuousWithinAt_Iio_of_iInf_le
      refine J.le_stepInClosure x a _ ?_
      exact fun b hb => iInf₂_le b hb
    integrable_mul := by
      obtain ⟨g, ξ, rfl⟩ := x.exists_eq
      exact antitone.integrable_mul_of_tails_le_exp (J.tail_le g ξ) }
theorem filtration_smul (a : ℝ≥0) : J.filtration (a • x) = a • J.filtration x := by
  have of_ne {a : ℝ≥0} (ha : a ≠ 0) (x) : J.filtration (a • x) = a • J.filtration x := by
    refine RealFiltration.ext fun b => ?_
    have label : ((a • x, -b) : Label) = a • (x, -(b / a)) := by
      simp [NNReal.smul_def a, mul_div_cancel₀, ha]
    calc J.stepInClosure (a • x, -b)
      _ = J.stepInClosure (x, -(b / a)) :=
          label ▸ Subtype.ext (Subtype.ext (J.stepLattice_smul ha _))
      _ = (a • J.filtration x).step b := (step_smul ha (J.filtration x) b).symm
  obtain rfl | ha := eq_or_ne a 0
  ·
    have double : ‖J.filtration 0‖ = 2 * ‖J.filtration 0‖ := by
      simpa [CatZeroCone.norm_smul] using congrArg norm (of_ne two_ne_zero 0)
    simpa [two_mul, CatZeroCone.norm_eq_zero] using double
  · exact of_ne ha x
theorem filtration_ofCoeffs_add (ξ η) :
    J.filtration (.ofCoeffs (ξ + η)) = (ConeAdd.coneAdd (J.filtration (.ofCoeffs ξ)) (J.filtration (.ofCoeffs η))) :=
  eq_coneAdd_of_step_mem_uIcc fun a b => Set.mem_uIcc_of_apply Subquotient.coe_le_coe <| by
    simpa only [frame, one_smul, Prod.mk_add_mk, ← neg_add] using!
      J.step_add_mem_uIcc 1 (ξ, -a) (η, -b)
theorem variance_le : siteVariance ξ ≤ 2 ^ 18 * ‖J.filtration (g • .ofCoeffs ξ)‖ ^ 2 := by
  wlog variance : siteVariance ξ = 12 generalizing ξ
  ·
    obtain zero | pos := (siteVariance_nonneg (ξ := ξ)).eq_or_lt
    · simp [← zero, sq_nonneg]
    let c : ℝ≥0 := ⟨√(12 / siteVariance ξ), Real.sqrt_nonneg _⟩
    have square : (c : ℝ) ^ 2 = 12 / siteVariance ξ := Real.sq_sqrt (by positivity)
    have scaled := this (c • ξ) (by simp [NNReal.smul_def, square, pos.ne'])
    rw [← PartitionProfile.nnreal_smul_smul_ofCoeffs] at scaled
    simpa [J.filtration_smul, CatZeroCone.norm_smul, mul_pow, mul_left_comm (2 ^ 18 : ℝ),
      NNReal.smul_def, square, pos] using scaled
  set x := g • PartitionProfile.ofCoeffs ξ
  let F := J.filtration x
  let P := 1 - val (F.step (-1))
  have often := calc (3 ^ 5)⁻¹
    _ ≤ Real.exp (-5) := by
        grw [Real.exp_neg, ← Real.exp_one_lt_three, Real.exp_one_pow, Nat.cast_ofNat]
    _ ≤ J.pairLogVolume (x, 1) 0 - J.pairLogVolume (x, 1) (-5) :=
        J.le_pairLogVolume_sub g ξ variance
    _ ≤ 5 * P := by
        simpa [P, F, filtration, dim_stepInClosure] using! J.pairLogVolume_sub_le (x, 1) 5
  have chebyshev : P ≤ ‖F‖ ^ 2 := by simpa [P, tail_eq] using F.tail_mul_sq_le (-1)
  linarith
theorem dist_truncate_sq_le (r : ℝ≥0) : dist (J.filtration x) ((J.filtration x).truncate r) ^ 2 ≤
    Real.exp (2 ^ 17 * ‖J.filtration x‖ ^ 2 + 5 - r) := by
  obtain ⟨g, ξ, rfl⟩ := x.exists_eq
  calc _ ≤ 4 * Real.exp (siteVariance ξ / 2 + 1 - r) :=
        RealFiltration.dist_truncate_sq_le _ (by exact J.tail_le g ξ) r
    _ ≤ Real.exp 4 * Real.exp (siteVariance ξ / 2 + 1 - r) := by
        gcongr
        linarith [Real.add_one_le_exp 4]
    _ ≤ _ := by
        rw [← Real.exp_add]
        exact Real.exp_le_exp.2 (by linarith [J.variance_le g ξ])
theorem norm_filtration_coin_pos : 0 < ‖J.filtration (.block 1 {(2, 0)})‖ := by
  refine (CatZeroCone.norm_nonneg _).lt_of_ne' fun zero => (Real.log_pos one_lt_two).not_ge ?_
  calc Real.log 2
    _ ≤ 2 ^ 18 * ‖J.filtration (.block 1 {(2, 0)})‖ ^ 2 := by
        simpa [siteVariance, Finsupp.indicator_singleton, PartitionProfile.block] using
          J.variance_le 1 (.indicator {(2, 0)} fun _ _ => 1)
    _ = 0 := by simp [zero]
def normalizingFactor : ℝ≥0 := .mk (√(Real.log 2) / ‖J.filtration (.block 1 {(2, 0)})‖)
  (by positivity [J.norm_filtration_coin_pos])
def model : GaussianModel K where
  M := (Subquotient.rankModule (definableClosure J) (Ideal.Quotient.mk _))
  action := J.definableClosure.action _ (J.placeModule.rayAction.comp J.action) fun g ι _ =>
    let c := J.placeModule.rayAction (J.action g)
    let definable := {A : J.placeModule.genericFibre.Sub ι | IsDefinableFrom (Set.range J.step) A}
    have moves : Set.MapsTo c.app definable definable := fun _ hA =>
      hA.app c (Set.forall_mem_range.2 fun p => ⟨_, J.step_smul g p⟩)
    moves.closure c.continuous_app
  filtration x := J.filtration (J.normalizingFactor • x)
  filtration_smul g x := by
    rw [← smul_comm]
    exact RealFiltration.ext fun b => Subtype.ext (J.step_smul g (_, -b))
  filtration_nnreal_smul a x := by rw [smul_comm, J.filtration_smul]
  filtration_ofCoeffs_add ξ η := by
    simp only [← PartitionProfile.ofCoeffs_smul, smul_add, J.filtration_ofCoeffs_add]
  norm_sq_eq := by
    simp [filtration_smul, CatZeroCone.norm_smul, normalizingFactor,
      J.norm_filtration_coin_pos.ne', Real.log_nonneg]
theorem steps_model : J.model.steps = Set.range J.stepInClosure :=
  have pos : 0 < J.normalizingFactor := div_pos (by positivity) J.norm_filtration_coin_pos
  ((MulAction.surjective₀ pos.ne').prodMap neg_surjective).range_comp J.stepInClosure
theorem dense_isDefinableFrom ι [Fintype ι] :
    Dense {A : J.model.M.Sub ι | IsDefinableFrom J.model.steps A} := by
  have onto : {A | IsDefinableFrom (Set.range J.step) A} ⊆
      J.toRays.app '' {A : J.model.M.Sub ι | IsDefinableFrom J.model.steps A} := fun _ hA =>
    hA.exists_app_eq J.toRays <| Set.range_subset_iff.2 fun p =>
      ⟨J.stepInClosure p, J.steps_model.ge ⟨p, rfl⟩, rfl⟩
  exact Subquotient.isUniformInducing_coe.isInducing.dense_iff.2 fun X => closure_mono onto X.2
theorem dim_span_step (v : Matrix ρ κ K) (p : κ → Label) :
    dim ((Sub.box fun i => J.stepInClosure (p i)).map v) =
      dim ((Sub.box fun i => J.step (p i)).map v) := by
  refine (J.toRays.dim_app _).symm.trans (congrArg dim ?_)
  exact (J.toRays.app_map ..).trans (congrArg _ (J.toRays.isLax.map_box _))
end Gaussian.GaussianLogVolume
end
end


-- New.Model.Gaussian.Rank.DilationSlope
section
open Matrix Filter Topology Discrete PartitionProfile ValuedModule
open scoped NNReal
noncomputable section
namespace Gaussian
variable {O ρ κ : Type} [CommRing O] [Fintype ρ] [Fintype κ]
namespace GaussianRank
section Rate
variable (N : GaussianRank O) (t : ℝ≥0) (v : Matrix ρ κ O) (p : κ → Label)
  (g : κ → LocalPerm) (a : κ → (Site →₀ ℝ) × ℝ)
theorem rank_zero_one [DecidableEq κ] :
    N.rank 0 (frames g a) (1 : Matrix κ κ O) = ∑ i, laplace (a i) := by
  simpa using N.rank_one g 0 a
theorem rank_zero_le : N.rank 0 (frames g a) v ≤ ∑ i, laplace (a i) := by
  classical
  simpa [← N.rank_zero_one g] using!
    N.rank_mul_mul_le (b := 0) 1 (p := v) .const (.one (a := frames g a))
theorem dilationSlope_rotate (a) :
    (N.rotate a).dilationSlope t v p = N.dilationSlope t v (Symmetry.rotation a • p) := by
  simp [dilationSlope, rotate, Pi.smul_def, Pi.zero_def, Prod.zero_eq_mk, smul_comm _ t]
theorem dilationSlope_localPerm_smul (g : LocalPerm) :
    N.dilationSlope t v (g • p) = N.dilationSlope t v p := by
  let φ := Symmetry.ofLocalPerm g
  have moved : N.rank (φ • 0) (φ • t • p) v = N.rank 0 (t • p) v := N.rank_localPerm_smul ..
  simpa [Pi.smul_def, Pi.zero_def, Prod.zero_eq_mk, smul_comm φ] using!
    congr(($moved - Fintype.card ρ) / t)
theorem convexOn_dilationSlope :
    ConvexOn ℝ .univ (N.dilationSlope t v <| frames g ·) := by
  have rank : ConvexOn ℝ .univ fun a => N.rank 0 (t • frames g a) v := by
    simpa [← frames_smul] using!
      (N.convexOn 0 g v).comp_linearMap ((t : ℝ) • .id)
  simpa [dilationSlope, div_eq_inv_mul] using!
    (rank.add_const (-Fintype.card ρ : ℝ)).smul (inv_nonneg.2 t.2)
theorem convexOn_rank_smul : ConvexOn ℝ .univ fun s : ℝ => N.rank 0 (frames g (s • a)) v :=
  (N.convexOn 0 g v).comp_linearMap (.toSpanSingleton ℝ _ a)
theorem tendsto_rank_smul_add (b) (e : κ → ℝ) :
    Tendsto (fun t : ℝ≥0 => N.rank b (e +ᵥ t • p) v) (𝓝 0)
      (𝓝 (N.rank b (0, e ·) v)) := by
  obtain ⟨g, a, rfl⟩ := exists_frames p
  let f (t : ℝ) := N.rank b (frames g (t • a + (0, e ·))) v
  have convex : ConvexOn ℝ .univ f :=
    ((N.convexOn b g v).translate_left _).comp_linearMap (.toSpanSingleton ℝ _ a)
  have scaled (t : ℝ≥0) : N.rank b (e +ᵥ t • frames g a) v = f t := by
    rw [← frames_smul]
    simp [f, Pi.vadd_def', Label.vadd_def, frames.eq_unfold, frame, NNReal.smul_def]
  have origin : N.rank b (0, e ·) v = f 0 := by simp [f, frames.eq_unfold]
  simp only [scaled, origin]
  exact (convex.locallyLipschitz.continuous.comp NNReal.continuous_coe).tendsto 0
variable {t v}
theorem rank_zero_zero (hv : v.mulVec.Surjective) : N.rank 0 0 v = Fintype.card ρ := by
  classical
  obtain ⟨w, hw⟩ := mulVec_surjective_iff_exists_right_inverse.1 hv
  have identity : N.rank 0 0 (1 : Matrix ρ ρ O) = Fintype.card ρ := by
    simpa using N.rank_one (ι := ρ) 1 0 0
  rw [← identity]
  apply le_antisymm
  · exact v.one_mul ▸ N.rank_mul_right_le 0 0 0 1 v .const
  · exact hw ▸ N.rank_mul_right_le 0 0 0 v w .const
theorem dilationSlope_eq_slope (hv : v.mulVec.Surjective) : N.dilationSlope t v (frames g a) =
    slope (fun s : ℝ => N.rank 0 (frames g (s • a)) v) 0 t := by
  simp [dilationSlope, slope_def_field, ← frames_smul, NNReal.smul_def, N.rank_zero_zero hv]
theorem dilationSlope_mem_Icc (hv : v.mulVec.Surjective) (ht : t ∈ Set.Ioc 0 1) :
    N.dilationSlope t v (frames g a) ∈
      Set.Icc (Fintype.card ρ - ∑ i, laplace (-a i)) (∑ i, laplace (a i) - Fintype.card ρ) := by
  obtain ⟨pos, le_one⟩ := ht
  let f (s : ℝ) := N.rank 0 (frames g (s • a)) v
  have zero := N.rank_zero_zero hv
  have mono := (N.convexOn_rank_smul v g a).slope_mono (Set.mem_univ 0)
  rw [N.dilationSlope_eq_slope g a hv]
  constructor
  · calc _ ≤ Fintype.card ρ - f (-1) := by
          gcongr
          unfold f
          erw [neg_one_smul ℝ a]
          simpa using N.rank_zero_le v g (-a)
      _ = slope f 0 (-1) := by simp [slope_def_field, f, zero, div_neg]
      _ ≤ slope f 0 t := mono (by simp) (by simpa using pos.ne') (by linarith [t.coe_nonneg])
  · calc slope f 0 t ≤ slope f 0 1 := mono (by simpa using pos.ne') (by simp) le_one
      _ ≤ _ := by simpa [slope_def_field, f, zero] using N.rank_zero_le v g a
theorem tendsto_dilationSlope_smul_sub (hv : v.mulVec.Surjective) {c : ℝ≥0} (pos : 0 < c) :
    Tendsto (fun t => N.dilationSlope t v (c • p) - c * N.dilationSlope t v p) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨y, limit⟩ : ∃ y, Tendsto (N.dilationSlope · v p) (𝓝[>] 0) (𝓝 y) := by
    obtain ⟨g, a, rfl⟩ := exists_frames p
    have deriv := (N.convexOn_rank_smul v g a).hasDerivWithinAt_rightDeriv_of_mem_interior
      (x := 0) (by simp)
    exact ⟨_, by simpa only [N.dilationSlope_eq_slope g a hv] using!
      ((hasDerivWithinAt_iff_tendsto_slope' (by simp)).1 deriv).comp (NNReal.map_coe_nhdsGT 0).le⟩
  have small : Tendsto (· * c) (𝓝[>] 0) (𝓝[>] 0) := by
    simpa using TendstoNhdsWithinIoi.mul_const (c := 0) pos tendsto_id
  have scaled (t) : N.dilationSlope t v (c • p) = c * N.dilationSlope (t * c) v p := by
    simp only [dilationSlope, mul_smul, NNReal.coe_mul]
    field
  simpa [scaled, mul_sub] using ((limit.comp small).sub limit).const_mul (c : ℝ)
end Rate
end GaussianRank
end Gaussian
end
end

-- New.ModP.Family.Indicator
section
open Function Discrete CatZeroCone MetricLattice
open scoped NNReal RealInnerProductSpace
noncomputable section
namespace ModP
open CenteredFamily IsSelfAbsorbing
variable {X : Type*} [CatZeroCone X] [EntropyCone X] {Γ Δ Θ : Type}
  [Finite Γ] [Finite Δ] [Finite Θ] [AddCommGroup Γ] [AddCommGroup Δ] [AddCommGroup Θ]
variable (X Γ) in
structure Indicator where
  family : CenteredFamily X Γ
  protected le_self : family ≤ family
  protected le_one : family ≤ 1
  protected inner_one : ⟪family, 1⟫ = ‖family‖ ^ 2
theorem Indicator.ext  {x y : Indicator X Γ}
    (hp0 : x.family = y.family) : x = y := by
  cases x
  cases y
  cases hp0
  rfl
namespace Indicator
variable {e e' : Indicator X Γ} {w : Indicator X Δ} {g : Δ →+ Γ}
instance : e.family.IsSelfAbsorbing := .of_le e.le_self e.le_one
theorem leAlong_one (f : Δ → Γ) : LeAlong f e.family 1 :=
  .of_le_left e.le_one (one_leAlong_infoComp f id)
theorem joinAlong_le_one : e.family.joinAlong w.family g ≤ 1 :=
  joinAlong_leAlong (leAlong_one _) w.le_one
theorem inner_one_meetAlong_and_joinAlong :
    ⟪e.family.meetAlong w.family g, 1⟫ = ‖e.family.meetAlong w.family g‖ ^ 2 ∧
      ⟪e.family.joinAlong w.family g, 1⟫ = ‖e.family.joinAlong w.family g‖ ^ 2 := by
  set m := e.family.meetAlong w.family g
  set j := e.family.joinAlong w.family g
  have total : ⟪m, 1⟫ + ⟪j, 1⟫ = ‖m‖ ^ 2 + ‖j‖ ^ 2 := by
    rw [mass_meetAlong_add_mass_joinAlong, norm_meetAlong_sq_add, e.inner_one, w.inner_one]
  have meet : ‖m‖ ^ 2 ≤ ⟪m, 1⟫ := norm_sq_le_inner_of_le (meetAlong_le e.le_one)
  have join : ‖j‖ ^ 2 ≤ ⟪j, 1⟫ := norm_sq_le_inner_of_le joinAlong_le_one
  constructor <;> linarith
variable (e w g) in
protected abbrev meetAlong : Indicator X Γ :=
  ⟨e.family.meetAlong w.family g, le_self, meetAlong_le e.le_one,
    inner_one_meetAlong_and_joinAlong.1⟩
variable (e w g) in
protected abbrev joinAlong : Indicator X Δ :=
  ⟨e.family.joinAlong w.family g, le_self, joinAlong_le_one, inner_one_meetAlong_and_joinAlong.2⟩
instance : Lattice (Indicator X Γ) where
  le e e' := e.family ≤ e'.family
  le_refl := Indicator.le_self
  le_trans _ _ _ := CenteredFamily.le_trans
  le_antisymm _ _ le ge := Indicator.ext (eq_of_le_of_ge le ge)
  sup e e' := e.joinAlong e' (.id Γ)
  le_sup_left _ _ := leAlong_joinAlong_left
  le_sup_right _ _ := le_joinAlong_right
  sup_le _ _ _ := joinAlong_leAlong
  inf e e' := e.meetAlong e' (.id Γ)
  inf_le_left _ _ := meet_le_left
  inf_le_right _ _ := meet_le_right
  le_inf _ _ _ h h' := leAlong_meetAlong h h'
instance : BoundedOrder (Indicator X Γ) where
  top := ⟨1, le_self, le_self, inner_self _⟩
  le_top := Indicator.le_one
  bot := ⟨0, le_self, CenteredFamily.zero_le _, by simp⟩
  bot_le _ := CenteredFamily.zero_le _
theorem family_mono (le : e ≤ e') : e.family ≤ e'.family := le
@[simp] theorem family_top : (⊤ : Indicator X Γ).family = 1 := rfl
@[simp] theorem family_bot : (⊥ : Indicator X Γ).family = 0 := rfl
instance : ValuedLattice (Indicator X Γ) where
  val e := ⟪e.family, 1⟫
  val_sup_add_val_inf e e' :=
    (add_comm ..).trans (mass_meetAlong_add_mass_joinAlong e.family e'.family _)
  val_mono _ _ le := by simpa using LeAlong.inner_one_le le
theorem val_eq_norm_sq : val e = ‖e.family‖ ^ 2 := e.inner_one
theorem inner_family_one : ⟪e.family, 1⟫ = val e := rfl
theorem inner_family : ⟪e.family, e'.family⟫ = val (e ⊓ e') := by
  refine le_antisymm ?_ ?_
  ·
    have super : ⟪e.family, e.family⟫ + ⟪e.family, e'.family⟫ ≤
        ⟪e.family, (e ⊓ e').family⟫ + ⟪e.family, 1⟫ :=
      inner_add_inner_le_inner_meet_add e.le_one e'.le_one le_self le_self
    rw [inner_self, ← val_eq_norm_sq, inner_family_one, add_comm, add_le_add_iff_right] at super
    refine super.trans ?_
    rw [inner_comm, ← inner_family_one]
    exact inner_le_inner e.le_one
  ·
    rw [val_eq_norm_sq]
    refine (norm_sq_le_inner_of_le (family_mono (inf_le_left : e ⊓ e' ≤ e))).trans ?_
    rw [inner_comm]
    exact inner_le_inner (family_mono inf_le_right)
theorem dist_family_sq : dist e.family e'.family ^ 2 = relVal e e' + relVal e' e := by
  rw [dist_sq_eq, inner_family, ← val_eq_norm_sq, ← val_eq_norm_sq, relVal, relVal,
    inf_comm e']
  ring
instance : MetricLattice (Indicator X Γ) where
  dist e e' := dist e.family e'.family ^ 2
  dist_self := by simp
  dist_comm := by simp [dist_comm]
  dist_triangle a b c := by
    simp only [dist_family_sq]
    linarith [relVal_triangle a b c, relVal_triangle c b a]
  eq_of_dist_eq_zero zero := Indicator.ext (by simpa using zero)
  dist_eq a b := by
    rw [dist_family_sq, relVal_eq_val_sup_sub, relVal, inf_comm]
    ring
theorem isUniformEmbedding_family : IsUniformEmbedding (family : Indicator X Γ → _) :=
  Metric.isUniformEmbedding_iff'.2
    ⟨fun ε pos => ⟨ε ^ 2, by positivity, fun lt => lt_of_pow_lt_pow_left₀ 2 pos.le lt⟩,
      fun δ pos => ⟨√δ, by positivity, fun lt => (Real.lt_sqrt dist_nonneg).1 lt⟩⟩
instance : CompleteSpace (Indicator X Γ) := by
  refine isUniformEmbedding_family.isUniformInducing.completeSpace (IsClosed.isComplete ?_)
  have range_eq : Set.range (family : Indicator X Γ → _) =
      {x | x ≤ x} ∩ {x | x ≤ 1} ∩ {x | ⟪x, 1⟫ = ‖x‖ ^ 2} :=
    Set.ext fun x => ⟨fun ⟨e, eq⟩ => eq ▸ ⟨⟨e.le_self, e.le_one⟩, e.inner_one⟩,
      fun ⟨⟨self, le⟩, mass⟩ => ⟨⟨x, self, le, mass⟩, rfl⟩⟩
  rw [range_eq]
  refine .inter (isSubcone_le_self.isClosed.inter ?_) (isClosed_eq (continuous_id.coneInner continuous_const) (continuous_id.coneNorm.pow 2))
  exact isClosed_leAlong continuous_id continuous_const
instance : CompleteMetricLattice (Indicator X Γ) where
  val_bot := inner_zero_left _
variable (e g) in
def restrict : Indicator X Δ := e.joinAlong ⊥ g
variable (w g) in
def preimage : Indicator X Γ := .meetAlong ⊤ w g
theorem restrict_le_iff : e.restrict g ≤ w ↔ LeAlong g e.family w.family := restrict_leAlong_iff
theorem le_preimage_iff : e ≤ w.preimage g ↔ LeAlong g e.family w.family :=
  (leAlong_meetAlong_iff (f := .id Γ)).trans (and_iff_right e.le_one)
variable (X g) in
theorem gc_restrict_preimage :
    GaloisConnection (restrict · g : Indicator X Γ → _) (preimage · g) :=
  fun _ _ => restrict_le_iff.trans le_preimage_iff.symm
variable (e g) in
protected abbrev kernel : Indicator X Γ := e ⊓ preimage ⊥ g
theorem le_kernel_iff : e' ≤ e.kernel g ↔ e' ≤ e ∧ e'.restrict g = ⊥ := by
  rw [le_inf_iff, ← gc_restrict_preimage X g, le_bot_iff]
@[simp] theorem restrict_kernel : (e.kernel g).restrict g = ⊥ := (le_kernel_iff.1 le_rfl).2
theorem restrict_mono (le : e ≤ e') : e.restrict g ≤ e'.restrict g :=
  (gc_restrict_preimage X g).monotone_l le
theorem restrict_sup : (e ⊔ e').restrict g = e.restrict g ⊔ e'.restrict g :=
  (gc_restrict_preimage X g).l_sup
theorem restrict_restrict (f : Θ →+ Δ) : (e.restrict g).restrict f = e.restrict (g.comp f) :=
  eq_of_forall_ge_iff fun _ =>
    (restrict_le_iff.trans restrict_leAlong_iff).trans restrict_le_iff.symm
@[simp] theorem restrict_id : e.restrict (.id Γ) = e :=
  eq_of_forall_ge_iff fun _ => restrict_le_iff
theorem restrict_eq_bot (zero : ∀ d, g d = 0) : e.restrict g = ⊥ :=
  bot_unique (restrict_le_iff.2 (LeAlong.zero.congr fun d => (zero d).symm))
variable (e g) in
theorem val_kernel_add : val (e.kernel g) + val (e.restrict g) = val e := by
  have kernel : e.kernel g = e.meetAlong ⊥ g := eq_of_forall_le_iff fun _ => by
    rw [le_inf_iff, le_preimage_iff]
    exact (leAlong_meetAlong_iff (f := .id Γ)).symm
  simpa [kernel] using! mass_meetAlong_add_mass_joinAlong e.family 0 g
theorem continuous_restrict : Continuous (restrict · g : Indicator X Γ → _) := by
  refine LipschitzWith.continuous <| .mk_one fun a b =>
    dist_apply_le_of_val_sub_le (fun _ _ => restrict_mono) ?_
  have kernel_le : val ((a ⊓ b).kernel g) ≤ val ((a ⊔ b).kernel g) :=
    val_mono (inf_le_inf_right _ inf_le_sup)
  linarith [val_kernel_add (a ⊔ b) g, val_kernel_add (a ⊓ b) g]
theorem restrict_inf (kernel : preimage ⊥ g ≤ e') :
    (e ⊓ e').restrict g = e.restrict g ⊓ e'.restrict g := by
  have meet : val (e.kernel g) + val ((e ⊓ e').restrict g) = val (e ⊓ e') := by
    simpa only [inf_assoc, inf_of_le_right kernel] using val_kernel_add (e ⊓ e') g
  have join : val (e'.kernel g) + val (e.restrict g ⊔ e'.restrict g) = val (e ⊔ e') := by
    simpa only [restrict_sup, inf_of_le_right kernel, inf_of_le_right (le_sup_of_le_right kernel)]
      using val_kernel_add (e ⊔ e') g
  refine eq_of_le_of_val_le ((gc_restrict_preimage X g).monotone_l.map_inf_le ..) ?_
  linarith [val_kernel_add e g, val_kernel_add e' g, val_sup_add_val_inf e e',
    val_sup_add_val_inf (e.restrict g) (e'.restrict g)]
abbrev im (U : Indicator X (Γ × Δ)) : Indicator X Γ := U.restrict (.inl Γ Δ)
abbrev ker (U : Indicator X (Γ × Δ)) : Indicator X Δ :=
  (U.kernel (.inl Γ Δ)).restrict (.inr Γ Δ)
theorem im_inf_im_le_ker_sup_ker {U V A B : Indicator X (Γ × Γ)}
    (left : A ≤ U) (right : A ≤ V) (left' : B.restrict (shearHom (.id Γ)) ≤ U) (right' : B ≤ V) :
    A.im ⊓ B.im ≤ U.ker ⊔ V.ker := by
  have gc := gc_restrict_preimage X (.inl Γ Γ)
  let K : Indicator X (Γ × Γ) := preimage ⊥ (.inl Γ Γ)
  let C := B ⊓ (K ⊔ A)
  let W := V ⊓ K ⊔ U
  have pair := calc C
    _ ≤ V ⊓ (K ⊔ A) := inf_le_inf_right _ right'
    _ = V ⊓ K ⊔ A := (inf_sup_assoc_of_le _ right).symm
    _ ≤ W := sup_le_sup_left left _
  have sheared : C.restrict (shearHom (.id Γ)) ≤ W :=
    le_sup_of_le_right ((restrict_mono inf_le_left).trans left')
  let δ := (AddMonoidHom.inl Γ Γ).comp (.snd Γ Γ)
  have difference : C.restrict δ ≤ W := by
    have absorbed : LeAlong (⇑(shearHom (.id Γ)) - id) C.family W.family :=
      (restrict_le_iff.1 sheared).sub pair
    exact restrict_le_iff.2 (absorbed.congr (by simp [δ]))
  have killed : C.restrict δ ≤ K :=
    gc.le_u (by rw [restrict_restrict, restrict_eq_bot (by simp [δ])])
  have im_sup : (K ⊔ A).im = A.im := by rw [im, restrict_sup, gc.l_u_bot, bot_sup_eq]
  calc A.im ⊓ B.im = B.im ⊓ (K ⊔ A).im := by rw [im_sup, inf_comm]
    _ = C.im := (restrict_inf le_sup_left).symm
    _ = (C.restrict δ).restrict (.inr Γ Γ) := (restrict_restrict (g := δ) (.inr Γ Γ)).symm
    _ ≤ (W ⊓ K).restrict (.inr Γ Γ) := restrict_mono (le_inf difference killed)
    _ = (U ⊓ K ⊔ V ⊓ K).restrict (.inr Γ Γ) := by
        rw [sup_inf_assoc_of_le _ inf_le_right, sup_comm]
    _ = U.ker ⊔ V.ker := restrict_sup
@[simp] theorem restrict_nsmul_one : (ModP.Indicator.restrict e (nsmulAddMonoidHom 1)) = e := by
  rw [show nsmulAddMonoidHom 1 = AddMonoidHom.id Γ by ext; simp, restrict_id]
theorem restrict_nsmul_restrict_nsmul (k l : ℕ) : (ModP.Indicator.restrict (ModP.Indicator.restrict e (nsmulAddMonoidHom k)) (nsmulAddMonoidHom l)) = (ModP.Indicator.restrict e (nsmulAddMonoidHom (k * l))) := by
  rw [restrict_restrict]
  congr 1
  ext
  simp [mul_smul]
theorem restrict_nsmul_le (k : ℕ) : (ModP.Indicator.restrict e (nsmulAddMonoidHom k)) ≤ e :=
  restrict_le_iff.2 ((le_self.zsmul k).congr (by simp))
theorem val_restrict (hg : IsBalanced g) : val (e.restrict g) = val e := by
  simp only [val_eq_norm_sq, restrict, family_bot, restrict_eq_comap hg, norm_comap]
end Indicator
end ModP
end
end

-- New.ModP.Family.Entropy
section
open Function Finset Real Discrete CatZeroCone
open Fintype (card)
open scoped NNReal RealInnerProductSpace
section
namespace ModP
end ModP
open ModP
variable {X : Type*} [CatZeroCone X] [EntropyCone X] {α β γ Γ Δ : Type}
  [Fintype Γ] [Nonempty Γ] [Fintype Δ] [Nonempty Δ] {Z : SampleSpace → α} {Z' : SampleSpace → β}
theorem ModP.inner_infoComp_one (κ : Γ → α) : ⟪infoComp X κ, 1⟫ = ‖infoComp X κ‖ ^ 2 := by
  obtain ⟨E, hE⟩ : ∃ E, Uniform E := ⟨_, uniform_uniformVariable Γ⟩
  suffices ⟪info X E, info X (κ ∘ E)⟫ = ‖info X (κ ∘ E)‖ ^ 2 by
    simpa [← infoComp_apply _ hE, ← CenteredFamily.one_apply hE, inner_comm]
  apply le_antisymm
  ·
    grw [inner_comm, hE.inner_info_le dependsOnVar_info (hE.dependsOnFinite.comp κ), inner_self]
  · exact norm_sq_le_inner_info hE.dependsOnFinite (.comp_left .rfl κ)
open CenteredFamily in
theorem ModP.norm_one_sq_le_of_card_le (le : card Γ ≤ card Δ) : ‖(1 : CenteredFamily X Γ)‖ ^ 2 ≤ ‖(1 : CenteredFamily X Δ)‖ ^ 2 := by
  obtain ⟨f⟩ := Embedding.nonempty_of_card_le le
  obtain ⟨⟨_⟩, ⟨_⟩⟩ := And.intro (nonempty_commRing Γ) (nonempty_commRing Δ)
  let r := ((1 : CenteredFamily X Δ)).restrict f
  have along : LeAlong f ((1 : ℝ≥0) • 1) r := by simpa using leAlong_joinAlong_left
  have above : (1 : ℝ≥0) • (1 : CenteredFamily X Γ) ≤ r := along.of_factorsThrough (f.injective.factorsThrough _)
  calc _ ≤ ‖r‖ ^ 2 := by simpa using norm_sq_le above
    _ ≤ _ := pow_le_pow_left₀ (CatZeroCone.norm_nonneg r) norm_restrict_le 2
theorem ModP.norm_one_sq : ‖(1 : CenteredFamily X Γ)‖ ^ 2 = log (card Γ) := by
  let Bit := Pattern {(2, 0)}
  have bit : ‖(1 : CenteredFamily X Bit)‖ ^ 2 = log (card Bit) := by
    simp [Bit, ← CenteredFamily.norm_apply 1 (pattern _), uniform_pattern, info_pattern,
      EntropyCone.norm_point_sq]
  have power {Γ : Type} [Fintype Γ] [Nonempty Γ] (k : ℕ) :
      ‖(1 : CenteredFamily X (Fin k → Γ))‖ ^ 2 = k * ‖(1 : CenteredFamily X Γ)‖ ^ 2 := by
    let E := uniformVariable (Fin k → Γ)
    have hE : Uniform E := uniform_uniformVariable _
    have sum : (1 : CenteredFamily X (Fin k → Γ)) E = coneSum univ fun i => (1 : CenteredFamily X Γ) (E · i) := by
      simp [hE, hE.apply, info_tuple hE]
    rw [← CenteredFamily.norm_apply _ E, sum, ← inner_self, CenteredFamily.inner_coneSum_apply hE]
    simp [inner_self]
  have mono {Γ Δ : Type} [Fintype Γ] [Nonempty Γ] [Fintype Δ] [Nonempty Δ] (k j : ℕ)
      (le : card Γ ^ k ≤ card Δ ^ j) : k * ‖(1 : CenteredFamily X Γ)‖ ^ 2 ≤ j * ‖(1 : CenteredFamily X Δ)‖ ^ 2 := by
    rw [← power, ← power]
    exact norm_one_sq_le_of_card_le (by simpa)
  have two : 1 < card Bit := by simp [Bit]
  have ratio : ‖(1 : CenteredFamily X Γ)‖ ^ 2 * log (card Bit) = ‖(1 : CenteredFamily X Bit)‖ ^ 2 * log (card Γ) :=
    mul_log_eq_mul_log_of_pow_le_pow Fintype.card_pos two mono mono
  rwa [bit, mul_comm, mul_right_inj' (log_pos (mod_cast two)).ne'] at ratio
theorem Discrete.Uniform.norm_info_sq (hZ : Uniform Z) :
    ‖info X Z‖ ^ 2 = log (Nat.card α) := by
  have := hZ.nonempty
  have := @Fintype.ofFinite α hZ.finite
  rw [← CenteredFamily.one_apply hZ, CenteredFamily.norm_apply, norm_one_sq,
    Nat.card_eq_fintype_card]
omit [Fintype Γ] [Nonempty Γ] in
theorem ModP.uniform_pair_table [AddGroup Γ] {κ : Γ → α} {E : SampleSpace → Γ}
    {R : SampleSpace → Γ → Table κ} (h : Uniform (pair E R)) :
    Uniform (pair E fun ω => (fun t => R ω (t - E ω) t : Table κ)) := by
  classical
  have reindex : Bijective fun ((e, r) : Γ × (Γ → Table κ)) => (e, fun t => r (t - e)) :=
    (Equiv.prodCongrRight fun e => (Equiv.subRight e).symm.arrowCongr (.refl (Table κ))).bijective
  have diagonal : IsBalanced fun (r : Γ → Table κ) => (fun t => r t t : Table κ) :=
    .piMap isBalanced_eval
  exact (h.comp (.of_bijective reindex)).comp (isBalanced_id.prodMap diagonal)
theorem ModP.norm_infoComp_sq_le (κ : Γ → α) : ‖infoComp X κ‖ ^ 2 ≤ univ.entropy κ := by
  classical
  obtain ⟨_⟩ := nonempty_commRing Γ
  obtain ⟨E, R, h⟩ := exists_uniform_pair Γ (Γ → Table κ)
  let τ ω : Table κ := fun t => R ω (t - E ω) t
  let Y := pair E τ
  have hY : Uniform Y := uniform_pair_table h
  obtain ⟨A, coordinates, names⟩ := Table.exists_rest κ
  let T (s : Γ) ω : Γ := τ ω (E ω + s)
  let B (s : Γ) ω := A (E ω + s, τ ω)
  let W (s : Γ) := pair (κ ∘ T s) (B s)
  have hTB (s) : Uniform (pair (T s) (B s)) :=
    have shifted := coordinates.comp ((AddGroup.addRight_bijective s).prodMap bijective_id)
    (hY.comp (.of_bijective shifted) :)
  have norm_W (s) : ‖info X (W s)‖ ^ 2 = ‖infoComp X κ‖ ^ 2 + log (card (Table κ)) := by
    rw [((hTB s).independent.comp_left κ).norm_info_pair_sq, ← infoComp_apply _ (hTB s).fst,
      CenteredFamily.norm_apply, (hTB s).snd.norm_info_sq, Nat.card_eq_fintype_card]
  have known (s) : (W s).FactorsThrough Y :=
    .comp_left .rfl fun p : Γ × Table κ => (κ (p.2 (p.1 + s)), A (p.1 + s, p.2))
  have hides (s) : (W s).FactorsThrough (pair E fun ω (j : {j // j ≠ s}) => R ω j) := by
    intro ω ω' eq
    obtain ⟨index, others⟩ : E ω = E ω' ∧ ∀ j ≠ s, R ω j = R ω' j := by
      simpa [funext_iff] using eq
    refine names.2 ⟨congr($index + s), fun t (ne : t ≠ E ω + s) => ?_⟩
    simp [τ, ← index, others, sub_eq_iff_eq_add', ne]
  have loss (s) : dist (info X Y) (info X (W s)) ^ 2 ≤ log (card Γ) - ‖infoComp X κ‖ ^ 2 := by
    simpa [hY.norm_info_sq, norm_W, log_mul, -Fintype.card_pi] using
      dist_info_sq_le (X := X) hY.dependsOnFinite (known s)
  have split : info X Y = (ConeAdd.coneAdd (info X τ) (info X E)) := (info_pair hY.independent).trans (coneAdd_comm ..)
  have forget : condProj E ((ConeAdd.coneAdd (info X τ) (info X E))) = info X E :=
    hY.independent.symm.condProj_coneAdd_eq_right dependsOnVar_info dependsOnVar_info
  have efron_stein := calc log (card (Table κ))
    _ = dist (info X Y) (condProj E (info X Y)) ^ 2 := by
      rw [split, forget, dist_coneAdd_self, hY.snd.norm_info_sq, Nat.card_eq_fintype_card]
    _ ≤ ∑ s, dist (info X Y) (info X (W s)) ^ 2 :=
      dist_condProj_sq_le_sum h (dependsOnVar_info.mono fun _ _ eq => by simp_all [Y, τ])
        fun s => dependsOnVar_info.mono (hides s)
    _ ≤ card Γ * (log (card Γ) - ‖infoComp X κ‖ ^ 2) := by
      grw [loss, sum_const, card_univ, nsmul_eq_mul]
  refine le_of_mul_le_mul_left ?_ (by positivity : (0 : ℝ) < card Γ)
  linarith [card_mul_entropy_add κ]
omit [Fintype Γ] in
theorem ModP.CenteredFamily.exists_leAlong_norm_le [Finite Γ] {M : Type} [Finite M] [AddCommGroup M]
    {x : CenteredFamily X M} {ϱ : ℝ≥0} (h : x ≤ ϱ • 1) (κ : α → M) (ζ : Γ → α) {D}
    (hD : Uniform D) : ∃ y, LeAlong (κ ∘ ζ) x y ∧ ‖y‖ ≤ ϱ * √(entropy (ζ ∘ D)) := by
  have := Fintype.ofFinite Γ
  refine ⟨_, leAlong_infoComp h κ ζ, ?_⟩
  grw [CatZeroCone.norm_smul, hD.entropy_comp, le_sqrt_of_sq_le (norm_infoComp_sq_le ζ)]
open CenteredFamily in
theorem ModP.CenteredFamily.LeAlong.exists_sub_infoComp {M : Type} [Finite M] [AddCommGroup M]
    {φ : Δ → M} {θ : ℝ≥0} {y : CenteredFamily X Δ} (h : LeAlong φ (θ • 1) y) :
    ∃ y' : CenteredFamily X Δ, ⟪y', 1⟫ + θ * univ.entropy φ ≤ ⟪y, 1⟫ ∧
      ∀ {N : Type} [Finite N] [AddCommGroup N] {f : Δ → N} {x δ},
        LeAlong f ((ConeAdd.coneAdd x (θ • 1))) y δ → LeAlong f x y' δ := by
  classical
  obtain ⟨⟨_⟩, ⟨_⟩⟩ := And.intro (nonempty_commRing Δ) (nonempty_commRing (Table φ))
  obtain ⟨A, coordinates, names⟩ := Table.exists_rest φ
  have hA : IsBalanced A := isBalanced_snd.comp (.of_bijective coordinates)
  let u := (ConeAdd.coneAdd (y.comap _ isBalanced_fst) ((θ • (1 : CenteredFamily X (Table φ))).comap A hA))
  let T (p : Δ × Table φ) : Δ := p.2 p.1
  let w p := (T p, p.1)
  let v := θ • infoComp X w
  have u_rest : LeAlong A (θ • 1) u := ((one_le_one.smul θ).comap_right hA).coneAdd_left _
  have v_entry : LeAlong T (θ • 1) v := (one_leAlong_infoComp Prod.fst w).smul θ
  have both : LeAlong (fun p => (T p, A p)) (θ • 1) ((ConeAdd.coneAdd u v)) :=
    (v_entry.coneAdd_left u).prodMk (u_rest.coneAdd_right v)
  have above : θ • 1 ≤ (ConeAdd.coneAdd u v) := both.of_factorsThrough (coordinates.1.factorsThrough _)
  obtain ⟨z, whole : (ConeAdd.coneAdd z (θ • 1)) = (ConeAdd.coneAdd u v)⟩ := exists_coneAdd_smul_one_eq above
  let m := z.map _ isBalanced_fst
  have marginal {N : Type} [Finite N] [AddCommGroup N] {f : Δ → N} {x δ}
      (le : LeAlong (f ∘ Prod.fst) x u δ) : LeAlong f x m δ := by
    have added : LeAlong (f ∘ Prod.fst) ((ConeAdd.coneAdd x (θ • 1))) ((ConeAdd.coneAdd z (θ • 1))) δ :=
      whole ▸ le.leAlong_coneAdd ((one_leAlong_infoComp (f ∘ Prod.snd) w).smul θ)
    exact added.of_add_smul_one.map_right
  have u_value : LeAlong (φ ∘ T) (θ • 1) u :=
    ((h.comap_right _).coneAdd_right _).congr fun p => (p.2 p.1).2.symm
  have index : LeAlong Prod.fst (θ • 1) u :=
    (u_value.prodMk u_rest).of_factorsThrough fun _ _ eq => (names.1 eq).1
  obtain ⟨y', sum : (ConeAdd.coneAdd y' (θ • 1)) = m⟩ := exists_coneAdd_smul_one_eq (marginal index)
  refine ⟨y', ?_, fun le =>
    .of_add_smul_one (sum ▸ marginal ((le.comap_right _).coneAdd_right _))⟩
  have forget : ⟪m, 1⟫ ≤ ⟪z, 1⟫ := by
    simpa using z.inner_map_add_comap_one_le bijective_id isBalanced_fst isBalanced_snd 0
  have mass_m : ⟪m, 1⟫ = ⟪y', 1⟫ + θ * ‖(1 : CenteredFamily X Δ)‖ ^ 2 := by
    rw [← sum, inner_coneAdd_one, CatZeroCone.inner_smul_left, inner_self]
  have masses := calc ⟪z, 1⟫ + θ * (‖(1 : CenteredFamily X Δ)‖ ^ 2 + ‖(1 : CenteredFamily X (Table φ))‖ ^ 2)
    _ = ⟪(ConeAdd.coneAdd z (θ • 1)), 1⟫ := by
      rw [← norm_prod_sq, one_prod_one, inner_coneAdd_one, CatZeroCone.inner_smul_left, inner_self]
    _ = ⟪u, 1⟫ + ⟪v, 1⟫ := by rw [whole, inner_coneAdd_one]
    _ = ⟪y, 1⟫ + θ * ‖(1 : CenteredFamily X (Table φ))‖ ^ 2 + θ * ‖infoComp X w‖ ^ 2 := by
      simp [u, v, inner_coneAdd_one, CatZeroCone.inner_smul_left, inner_self, inner_infoComp_one]
  have pair_le : ‖infoComp X w‖ ^ 2 + univ.entropy φ ≤ 2 * ‖(1 : CenteredFamily X Δ)‖ ^ 2 := by
    grw [norm_infoComp_sq_le w, norm_one_sq]
    exact entropy_pair_add_le isBalanced_fst fun p => (p.2 p.1).2
  linear_combination forget - mass_m + masses + (θ : ℝ) * pair_le
theorem ModP.norm_infoComp_sq (κ : Γ → α) : ‖infoComp X κ‖ ^ 2 = univ.entropy κ := by
  obtain ⟨_⟩ := nonempty_commRing Γ
  refine (norm_infoComp_sq_le κ).antisymm ?_
  let φ := invFun κ ∘ κ
  have above : LeAlong φ ((1 : ℝ≥0) • 1) (infoComp X κ) := by
    simpa using CenteredFamily.one_leAlong_infoComp _ κ
  obtain ⟨y, mass, -⟩ := above.exists_sub_infoComp
  calc univ.entropy κ
    _ ≤ univ.entropy φ := entropy_le_of_factorsThrough fun _ _ eq => by
      simpa [φ, invFun_eq] using congrArg κ eq
    _ ≤ ⟪y, 1⟫ + (1 : ℝ≥0) * univ.entropy φ := by
      simpa using y.zero_le.inner_one_le
    _ ≤ ⟪infoComp X κ, 1⟫ := mass
    _ = ‖infoComp X κ‖ ^ 2 := inner_infoComp_one κ
theorem ModP.norm_info_sq (hZ : DependsOnFinite Z) : ‖info X Z‖ ^ 2 = entropy Z := by
  obtain ⟨I, κ, rfl⟩ := hZ.exists_eq_comp_pattern
  have hT := uniform_pattern I
  rw [← infoComp_apply _ hT, CenteredFamily.norm_apply, norm_infoComp_sq, hT.entropy_comp]
theorem ModP.dist_info_pair_le (hZ : DependsOnFinite Z) (hZ' : DependsOnFinite Z') :
    dist (info X (pair Z Z')) (info X Z') ≤ √(entropy Z) := by
  refine Real.le_sqrt_of_sq_le ?_
  grw [dist_info_sq_le (hZ.prodMk hZ') (factorsThrough_pair_right ..),
    norm_info_sq (hZ.prodMk hZ'), norm_info_sq hZ', entropy_pair_le hZ hZ', add_sub_cancel_right]
theorem ModP.dist_info_le_of_iff {V : SampleSpace → γ} (hZ : DependsOnFinite Z)
    (hZ' : DependsOnFinite Z')
    (hV : DependsOnFinite V) (h : ∀ ω ω', V ω = V ω' → (Z ω = Z ω' ↔ Z' ω = Z' ω')) :
    dist (info X Z) (info X Z') ≤ 2 * √(entropy V) := by
  have same : info X (pair V Z) = info X (pair V Z') :=
    info_congr <| Setoid.ext fun ω ω' => by simpa [Setoid.ker_def] using h ω ω'
  grw [dist_triangle_left _ _ (info X (pair V Z)), dist_info_pair_le hV hZ, same,
    dist_info_pair_le hV hZ', two_mul]
end
end

-- New.WittVanishing.JetDuality.Defs
section
open MvPolynomial WittJet WittVector RealFiltration MetricLattice Finset CatZeroCone
open scoped NNReal
noncomputable section
theorem RealFiltration.step_fold_inf {L τ : Type*} [CompleteMetricLattice L] (T : Finset τ)
    (x : RealFiltration L) (f : τ → RealFiltration L) (a : ℝ) :
    step (T.fold (· ⊓ ·) x f) a = x.step a ⊓ T.inf fun t => (f t).step a := by
  induction T using cons_induction <;> simp [step_inf, inf_left_comm, *]
namespace WittVanishing
structure DistributionFiltrations (p : ℕ) [Fact p.Prime] (ι : Type) (n : ℕ) (L : Type*)
    [CompleteMetricLattice L] where
  x : WittIndex ι n → ℤ_[p] → RealFiltration L
  y : WittIndex ι n → RealFiltration L
  corner : WittIndex ι n ⊕ WittIndex ι n → ℝ
  ρ : ℕ
namespace DistributionFiltrations
variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] {n : ℕ} {L : Type*}
  [CompleteMetricLattice L] (P : DistributionFiltrations p ι n L) (z : ι → ℤ_[p])
  (T : Finset (WittIndex ι n)) (ω : WittIndex ι n → ℝ≥0) (θ γ : ℝ)
def weightGE : RealFiltration L :=
  (coneSum univ fun β => (ω β / ∑ β, ω β) • P.y β).shift
    (-(∑ β, ω β * P.corner (.inr β) + γ) / (∑ β, ω β) / P.ρ)
variable {P z T θ ω γ} {t : ℝ} {c : WittIndex ι n → ℝ}
theorem sum_div_mul (one_le : 1 ≤ ∑ β, ω β) :
    ∑ β, (ω β / ∑ β, ω β : ℝ≥0) * (t + P.corner (.inr β) / P.ρ + c β) =
      t + ((∑ β, ω β * P.corner (.inr β)) / P.ρ + ∑ β, ω β * c β) / ∑ β, ω β := by
  have ne : (∑ β, ω β : ℝ) ≠ 0 := mod_cast (one_pos.trans_le one_le).ne'
  simp [mul_add, add_div, sum_add_distrib, div_mul_eq_mul_div, ← mul_div_assoc, ← sum_div,
    ← sum_mul, ne, add_assoc, div_right_comm]
theorem iInf_step_le_step_weightGE (one_le : 1 ≤ ∑ β, ω β) (le : γ / P.ρ ≤ ∑ β, ω β * c β) :
    ⨅ β, (P.y β).step (t + P.corner (.inr β) / P.ρ + c β) ≤ (P.weightGE ω γ).step t := by
  refine (le_step_coneSum fun β => (iInf_le _ β).trans (step_le_step_smul ..)).trans
    (antitone_step _ ?_)
  grw [sum_div_mul one_le, ← le, ← add_div, div_right_comm, neg_div, neg_div, sub_neg_eq_add]
theorem step_weightGE_le (one_le : 1 ≤ ∑ β, ω β) (lt : ∑ β, ω β * c β < γ / P.ρ) :
    (P.weightGE ω γ).step t ≤ ⨆ β, (P.y β).step (t + P.corner (.inr β) / P.ρ + c β) := by
  refine step_coneSum_le (fun β _ lt => le_iSup_of_le β (step_smul_le_step lt)) _ ?_
  rw [sum_div_mul one_le, neg_div, neg_div, sub_neg_eq_add, div_right_comm, add_div _ γ]
  gcongr
theorem one_le_sum_one [Nonempty (WittIndex ι n)] : 1 ≤ ∑ β, (1 : WittIndex ι n → ℝ≥0) β := by
  simp [Nat.one_le_iff_ne_zero, -Fintype.card_sigma]
variable [DecidableEq ι]
variable (P) in
def window : RealFiltration L :=
  univ.fold (· ⊓ ·) (P.weightGE 1 0) fun β => P.weightGE (Pi.single β 1) 0
variable (P z T θ) in
def distributionsAt : RealFiltration L :=
  T.fold (· ⊓ ·) P.window fun β => (P.x β (z β.1)).shift ((θ - P.corner (.inl β)) / P.ρ)
theorem step_window [Nonempty (WittIndex ι n)] :
    P.window.step t = ⨅ β, (P.y β).step (t + P.corner (.inr β) / P.ρ) := by
  have mean : ⨅ β, (P.y β).step (t + P.corner (.inr β) / P.ρ + 0) ≤ (P.weightGE 1 0).step t :=
    iInf_step_le_step_weightGE one_le_sum_one (by simp)
  have single (β) :
      (P.weightGE (Pi.single β 1) 0).step t = (P.y β).step (t + P.corner (.inr β) / P.ρ) := by
    rw [weightGE, coneSum_eq_single (mem_univ β) fun _ ne => by simp [ne]]
    simp [Pi.single_apply, apply_ite, step_shift, neg_div]
  calc P.window.step t
    _ = (P.weightGE 1 0).step t ⊓ ⨅ β, (P.weightGE (Pi.single β 1) 0).step t := by
        rw [window, step_fold_inf, inf_univ_eq_iInf]
    _ = (P.weightGE 1 0).step t ⊓ ⨅ β, (P.y β).step (t + P.corner (.inr β) / P.ρ) := by
        simp only [single]
    _ = _ := inf_eq_right.2 (by simpa using mean)
theorem window_le (one_le : 1 ≤ ∑ β, ω β) : P.window ≤ P.weightGE ω 0 := fun t => by
  have := (nonempty_of_sum_ne_zero (one_pos.trans_le one_le).ne').to_type
  simpa [step_window] using iInf_step_le_step_weightGE (c := 0) one_le (by simp)
theorem le_distributionsAt_iff {U} : U ≤ P.distributionsAt z T θ ↔
    U ≤ P.window ∧ ∀ β ∈ T, U ≤ (P.x β (z β.1)).shift ((θ - P.corner (.inl β)) / P.ρ) :=
  fold_op_rel_iff_and le_inf_iff
theorem distributionsAt_anti : Antitone (P.distributionsAt z · θ) := fun _ _ subset =>
  le_distributionsAt_iff.2
    ((le_distributionsAt_iff.1 le_rfl).imp_right fun le β mem => le β (subset mem))
end DistributionFiltrations
abbrev orderGEAt {C n} (p : ℕ) [Fact p.Prime] (z : C → ℤ_[p]) (T : Finset (WittIndex C n))
    (θ : ℝ) : Submodule (AlgebraicClosure (ZMod p)) (JetRing (AlgebraicClosure (ZMod p)) C n) :=
  vanishingOrderGE (.ofPadicInt _ _ ∘ z)
    ((T : Set (WittIndex C n)).indicator (normalizedWeight p 1)) θ
theorem mem_orderGEAt_zero {C} {n p : ℕ} [Fact p.Prime] {z} {T : Finset (WittIndex C n)} (P) :
    P ∈ orderGEAt p z T 0 :=
  mem_vanishingOrderGE_zero (Set.indicator_nonneg fun v _ ↦ (normalizedWeight_pos v).le)
variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ} (δ : ℝ)
  {L : Type*} [CompleteMetricLattice L] (P : DistributionFiltrations p ι n L)
structure JetDuality (z : ι → ℤ_[p]) where
  distributionsAt_le {G : Type} {w : G → ι → ℤ_[p]} {y : ι → ℤ_[p]}
      {T : Finset (WittIndex ι n)} {θ : ℝ} {J : RealFiltration L}
      (zero_lemma : ∀ F ∈ weightLE (AlgebraicClosure (ZMod p)) (normalizedWeight p 1) (((DistributionFiltrations.ρ P : ℝ) / 2 ^ 30) * δ),
        (∀ g, F ∈ vanishingOrderGE (ofPadicInt p _ ∘ w g) (normalizedWeight p 1) δ) →
          padicEval (AlgebraicClosure (ZMod p)) n y F = 0)
      (weight_le : P.weightGE 1 ((DistributionFiltrations.ρ P : ℝ) / 2 ^ 30) ≤ J)
      (family_le : ∀ g, P.distributionsAt (w g) T (θ + 2) ≤ J) :
    P.distributionsAt y T θ ≤ J
  annihilator : RealFiltration L → Submodule (AlgebraicClosure (ZMod p)) (JetRing (AlgebraicClosure (ZMod p)) ι n)
  annihilator_sup (U U' : RealFiltration L) :
    annihilator (U ⊔ U') = annihilator U ⊓ annihilator U'
  le_annihilator_distributionsAt (w : ι → ℤ_[p]) {T : Finset (WittIndex ι n)} (θ : ℝ)
      (lower : IsLowerSet (T : Set (WittIndex ι n))) :
    orderGEAt p w T ((T.card * θ + 10 * (Fintype.card (WittIndex ι n))) * δ) ⊓
      weightLE _ (normalizedWeight p 1) ((((DistributionFiltrations.ρ P : ℝ) / 2 ^ 30) - 10 * (Fintype.card (WittIndex ι n))) * δ) ≤
    annihilator (P.distributionsAt w T θ)
  le_annihilator_weightGE {ω : ι → ℝ≥0} (le_one : ω ≤ 1)
      (one_le_sum : 1 ≤ ∑ β : WittIndex ι n, ω β.1) (γ : ℝ) :
    weightLE _ (normalizedWeight p (ω ·)) ((γ - 10 * (Fintype.card (WittIndex ι n))) * δ) ⊓
      weightLE _ (normalizedWeight p 1) ((((DistributionFiltrations.ρ P : ℝ) / 2 ^ 30) - 10 * (Fintype.card (WittIndex ι n))) * δ) ≤
    annihilator (P.weightGE (ω ·.1) γ)
  le_relVal {U : RealFiltration L} {F : JetRing (AlgebraicClosure (ZMod p)) ι n} (eval_ne : padicEval _ n z F ≠ 0)
      (mem : F ∈ annihilator U) :
    1 / (8 * P.ρ ^ (10 * (Fintype.card (WittIndex ι n)) + 1)) ≤ relVal (P.distributionsAt z univ 0) U
variable {δ P} in
def JetDuality.ofOrigin {z : ι → ℤ_[p]}
    (D : JetDuality δ { P with x β w := P.x β (z β.1 + w) } 0) : JetDuality δ P z :=
  let τ (y : ι → ℤ_[p]) := WittJet.translate (K := (AlgebraicClosure (ZMod p))) n (ofPadicInt p (AlgebraicClosure (ZMod p)) ∘ y)
  have value (y w F) : padicEval (AlgebraicClosure (ZMod p)) n w (τ y F) = padicEval _ n (w + y) F := by
    simp [τ, padicEval, eval_translate_eq_eval_add, Pi.add_def, Function.comp_def, add_comm]
  have order (y w F a c) : τ y F ∈ vanishingOrderGE (ofPadicInt p _ ∘ w) a c ↔
      F ∈ vanishingOrderGE (ofPadicInt p _ ∘ (w + y)) a c := by
    simp [τ, mem_vanishingOrderGE, WittJet.translate_translate, Pi.add_def, Function.comp_def]
  have point (w T θ) : P.distributionsAt w T θ = DistributionFiltrations.distributionsAt
      { P with x β w := P.x β (z β.1 + w) } (w + -z) T θ := by
    simp [DistributionFiltrations.distributionsAt]
    rfl
  { distributionsAt_le vanish heavy near := by
      simp only [point] at near ⊢
      refine D.distributionsAt_le (fun F low high => ?_) heavy near
      rw [← value]
      exact vanish _ (translate_mem_weightLE_normalizedWeight zero_le_one _ low)
        fun g => (order ..).2 (high g)
    annihilator U := (D.annihilator U).comap (τ z).toLinearMap
    annihilator_sup U U' := by rw [D.annihilator_sup, Submodule.comap_inf]
    le_annihilator_distributionsAt w T θ lower F hF := by
      rw [point]
      exact D.le_annihilator_distributionsAt _ θ lower ⟨(order ..).2 (by simpa using hF.1),
        translate_mem_weightLE_normalizedWeight zero_le_one _ hF.2⟩
    le_annihilator_weightGE hω one_le γ F hF := D.le_annihilator_weightGE hω one_le γ
      ⟨translate_mem_weightLE_normalizedWeight (fun _ => NNReal.coe_nonneg _) _ hF.1,
        translate_mem_weightLE_normalizedWeight zero_le_one _ hF.2⟩
    le_relVal ne kills := by
      simpa [point] using D.le_relVal (by simpa [value] using ne) kills }
end WittVanishing
end
end

-- New.WittVanishing.JetDuality.Pairing
section
open MvPolynomial Set
open Finsupp (single linearCombination)
noncomputable section
namespace WittJet
variable {ι : Type*} {p : ℕ} [Fact p.Prime] {K : Type*} [Field K] {n : ℕ}
  {ν : K × K →₀ K} {β : WittIndex ι n} {L E : WittIndex ι n →₀ ℕ} {G V : JetRing K ι n}
  {T : Set (WittIndex ι n)} {a : WittIndex ι n → ℝ} {c k δ θ θ' : ℝ} {w : ι → WittVector p K}
theorem monomial_mem_vanishingOrderGE : (translate n (-w) (monomial L (1 : K))) ∈ vanishingOrderGE w a (L.weight a) := by
  simp [mem_vanishingOrderGE, translate_translate, monomial_mem_weightGE]
theorem map₂_mem_of_forall_monomial {W : Type*} [AddCommGroup W] [Module K W]
    (f : JetRing K ι n →ₗ[K] JetRing K ι n →ₗ[K] W) {A : Submodule K W} (w : (ι → WittVector p K))
    (mem : ∀ L ∈ (translate n w G).support, ∀ E ∈ (translate n w V).support,
      f (translate n (-w) (monomial L (1 : K))) (translate n (-w) (monomial E (1 : K))) ∈ A) : f G V ∈ A := by
  have expansion (F : JetRing K ι n) :
      F = ∑ I ∈ (translate n w F).support, (translate n w F).coeff I • (translate n (-w) (monomial I (1 : K))) := by
    simpa [translate_translate] using map_eq_sum (translate n (-w)).toLinearMap
      (translate n w F)
  rw [expansion G, expansion V]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
  exact sum_mem fun E hE => A.smul_mem _ <| sum_mem fun L hL => A.smul_mem _ (mem L hL E hE)
variable (ν k δ) in
structure IsNearlyApolar (u : ℝ) : Prop where
  abs_sub_le {c e : ℕ} (hc : c * u ≤ k - δ) (he : e * u ≤ k) (moment_ne : ν.moment c e ≠ 0) :
    |(c + e) * u - k| ≤ δ
  coeff_zero {c e : ℕ} (hc : c * u ≤ k - δ) (he : e * u ∈ Ioc (k - δ) k) :
    (ν.moment c e).coeff 0 = 0 ^ c
variable (K) in
theorem exists_isNearlyApolar [Infinite K] [CharP K p] {k a δ : ℕ} (hk : k < p ^ (a + 1))
    (dvd : p ^ a ∣ δ) (β : WittIndex ι n) : ∃ ν : K × K →₀ K, IsNearlyApolar ν k δ ((normalizedWeight p (ι := ι) (n := n) 1) β) := by
  let r : ℕ := β.2.rev
  let u := (normalizedWeight p (ι := ι) (n := n) 1) β
  let H := k * p ^ r
  let D := δ * p ^ r
  have ⟨H_mul, D_mul⟩ : H * u = k ∧ D * u = δ := by
    simp [H, D, u, r, mul_assoc, pow_mul_normalizedWeight, -Fin.val_rev]
  have unit (j) (mem : j ∈ Icc D H) : (j.choose D : K) ≠ 0 := by
    have multiple : p ^ (a + r) ∣ D := pow_add p a r ▸ Nat.mul_dvd_mul_right dvd _
    have lt : j < p ^ (a + r + 1) := by
      grw [mem.2, add_right_comm, pow_add, mul_lt_mul_iff_left₀ (NeZero.pos _), hk]
    exact mt (CharP.cast_eq_zero_iff K p _).1 (Nat.not_dvd_choose_of_pow_dvd multiple mem.1 lt)
  obtain ⟨ν, hν⟩ : ∃ ν : K × K →₀ K, ∀ c e : ℕ, c + D ≤ H → e ≤ H →
      (ν.moment c e ≠ 0 → H ≤ c + e + D ∧ c + e ≤ H + D) ∧
        (¬e + D ≤ H → (ν.moment c e).coeff 0 = 0 ^ c) := exists_moment_eq_zero_pow unit
  have scale {i j : ℕ} : i ≤ j ↔ i * u ≤ j * u := by simp [u, normalizedWeight_pos]
  simp only [scale, Nat.cast_add, add_mul, H_mul, D_mul] at hν
  refine ⟨ν, fun {c e} hc he ne => ?_, fun {c e} hc he => ?_⟩
  · obtain ⟨lower, upper⟩ : k ≤ c * u + e * u + δ ∧ c * u + e * u ≤ k + δ :=
      (hν c e (by linarith) he).1 ne
    exact abs_le.2 ⟨by linarith, by linarith⟩
  · exact (hν c e (by linarith) he.2).2 (by linarith [he.1])
variable [DecidableEq ι]
variable (ν β) in
def axisPairing : JetRing K ι n →ₗ[K] JetRing K ι n →ₗ[K] JetRing K ι n :=
  ν.linearCombination K fun s =>
    (LinearMap.mul K _).compl₁₂ (substitute β s.1).toLinearMap (substitute β s.2).toLinearMap
theorem axisPairing_apply : axisPairing ν β G V =
    ∑ s ∈ ν.support, ν s • (substitute β s.1 G * substitute β s.2 V) := by
  simp [axisPairing, Finsupp.linearCombination_apply, Finsupp.sum]
theorem axisPairing_mem_supported (hG : G ∈ supported K T) (hV : V ∈ supported K T) :
    axisPairing ν β G V ∈ supported K (T \ {β}) := by
  rw [axisPairing_apply]
  exact sum_mem fun s _ => Subalgebra.smul_mem _
    (mul_mem (substitute_mem_supported _ hG) (substitute_mem_supported _ hV)) _
theorem axisPairing_monomial (hL : ∀ v ∈ L.support, ¬β < v) (hE : ∀ v ∈ E.support, v ≤ β) :
    axisPairing ν β (translate n (-w) (monomial L (1 : K))) (translate n (-w) (monomial E (1 : K))) =
      (ν.moment (L β) (E β)).aeval (translate n (-w) (X β : JetRing K ι n) - X β) *
        ((translate n (-w) (monomial (L.erase β) (1 : K))) * (translate n (-w) (monomial (E.erase β) (1 : K)))) := by
  simp only [axisPairing_apply, substitute_translate_monomial _ _ hL,
    substitute_translate_monomial _ _ fun v hv => (hE v hv).not_gt,
    mul_mul_mul_comm _ (translate n (-w) (monomial (L.erase β) (1 : K)))]
  simp [Finsupp.moment, Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_mul]
namespace IsNearlyApolar
variable (hν : IsNearlyApolar ν k δ (normalizedWeight p 1 β))
  (hG : G ∈ supportedWeightLE p K (Ioi β)ᶜ (k - δ)) (hV : V ∈ supportedWeightLE p K (Iic β) k)
include hν hG hV
theorem eval_zero_axisPairing [CharP K p] (order : ∀ E ∈ V.support, k - δ < E.weight (normalizedWeight p (ι := ι) (n := n) 1)) :
    eval K n (0 : (ι → WittVector p K)) (axisPairing ν β G V) =
      eval K n (0 : (ι → WittVector p K)) G * eval K n (lastPoint p β : (ι → WittVector p K)) V := by
  have zero : axisPairing (ν - single (0, 1) 1) β G V ∈ (eval K n (0 : (ι → WittVector p K))).toLinearMap.ker := by
    refine map₂_mem_of_forall_monomial _ (0 : (ι → WittVector p K)) fun L hL E hE => ?_
    rw [translate_zero] at hL hE
    obtain ⟨top, light⟩ := mem_supportedWeightLE.1 hG L hL
    obtain ⟨top', light'⟩ := mem_supportedWeightLE.1 hV E hE
    rw [axisPairing_monomial top top']
    by_cases pure : E.erase β = 0
    ·
      have weight : E β * (normalizedWeight p (ι := ι) (n := n) 1) β = E.weight (normalizedWeight p (ι := ι) (n := n) 1) := by
        simpa [pure, eq_sub_iff_add_eq] using Finsupp.weight_erase (normalizedWeight p (ι := ι) (n := n) 1) E β
      have heavy : E β * (normalizedWeight p (ι := ι) (n := n) 1) β ∈ Ioc (k - δ) k := weight ▸ ⟨order E hE, light'⟩
      have moment : ((ν - single (0, 1) 1).moment (L β) (E β)).coeff 0 = 0 := by
        rw [map_sub, Polynomial.coeff_sub,
          hν.coeff_zero ((mul_normalizedWeight_le L).trans light) heavy]
        simp [Finsupp.moment, Polynomial.coeff_zero_eq_eval_zero]
      simp [← Polynomial.coeff_zero_eq_aeval_zero', moment, -map_sub]
    ·
      simp [eval_zero, constantCoeff_monomial, pure, -monomial_mul_monomial]
  have origin : eval K n (0 : (ι → WittVector p K)) (substitute β 0 G) = eval K n (0 : (ι → WittVector p K)) G := by
    simp [eval_zero, substitute, hom_bind₁, Function.update_apply, apply_ite]
  rw [eval_lastPoint hV.1]
  simpa [axisPairing, sub_eq_zero, origin] using zero
theorem axisPairing_mem_vanishingOrderGE (sign : 0 ≤ a ∨ w = 0) (abs_le : |a β| ≤ 1)
    (order : G ∈ vanishingOrderGE w (a * (normalizedWeight p (ι := ι) (n := n) 1)) θ) (order' : V ∈ vanishingOrderGE w (a * (normalizedWeight p (ι := ι) (n := n) 1)) θ') :
    axisPairing ν β G V ∈ vanishingOrderGE w (a * (normalizedWeight p (ι := ι) (n := n) 1)) (θ + θ' - (a β * k + δ)) := by
  refine map₂_mem_of_forall_monomial _ w fun L hL E hE => ?_
  obtain ⟨top, light⟩ :=
    mem_supportedWeightLE.1 (translate_mem_supportedWeightLE (IsUpperSet.Ioi β).compl w hG) L hL
  obtain ⟨top', light'⟩ :=
    mem_supportedWeightLE.1 (translate_mem_supportedWeightLE (.Iic β) w hV) E hE
  rw [axisPairing_monomial top top']
  by_cases zero : ν.moment (L β) (E β) = 0
  · simp [zero]
  have near : |(L β + E β) * (normalizedWeight p (ι := ι) (n := n) 1) β - k| ≤ δ := hν.abs_sub_le
    ((mul_normalizedWeight_le L).trans light) ((mul_normalizedWeight_le E).trans light') zero
  have lost : a β * ((L β + E β) * (normalizedWeight p (ι := ι) (n := n) 1) β - k) ≤ δ := by
    grw [le_abs_self (_ * _), abs_mul, abs_le, near, one_mul]
  have rest : θ + θ' - (a β * k + δ) ≤
      0 + ((L.erase β).weight (a * (normalizedWeight p (ι := ι) (n := n) 1)) + (E.erase β).weight (a * (normalizedWeight p (ι := ι) (n := n) 1))) := by
    simp only [Finsupp.weight_erase, Pi.mul_apply]
    linarith [mem_weightGE.1 order L hL, mem_weightGE.1 order' E hE]
  refine vanishingOrderGE_anti rest (SetLike.mul_mem_graded ?moment
    (SetLike.mul_mem_graded monomial_mem_vanishingOrderGE monomial_mem_vanishingOrderGE))
  obtain nonneg | rfl := sign
  · exact mem_vanishingOrderGE_zero (mul_nonneg nonneg fun v => (normalizedWeight_pos v).le)
  · simpa [← Polynomial.coeff_zero_eq_aeval_zero'] using
      SetLike.algebraMap_mem_graded (vanishingOrderGE (0 : (ι → WittVector p K)) (a * (normalizedWeight p (ι := ι) (n := n) 1))) _
theorem axisPairing_mem_weightLE (degree : G ∈ weightLE K (normalizedWeight p (ι := ι) (n := n) 1) c) :
    axisPairing ν β G V ∈ weightLE K (normalizedWeight p (ι := ι) (n := n) 1) (c + δ) := by
  have dual {θ F} : F ∈ vanishingOrderGE (0 : (ι → WittVector p K)) (-1 * (normalizedWeight p (ι := ι) (n := n) 1)) (-θ) ↔ F ∈ weightLE K (normalizedWeight p (ι := ι) (n := n) 1) θ :=
    mem_vanishingOrderGE_origin_iff (neg_one_mul _)
  have order : axisPairing ν β G V ∈ vanishingOrderGE (0 : (ι → WittVector p K)) (-1 * (normalizedWeight p (ι := ι) (n := n) 1)) (-c + -k - (-1 * k + δ)) :=
    hν.axisPairing_mem_vanishingOrderGE hG hV (.inr rfl) (by simp) (dual.2 degree) (dual.2 hV.2)
  exact dual.1 (vanishingOrderGE_anti (by linarith) order)
end IsNearlyApolar
variable {V : WittIndex ι n → JetRing K ι n} {k : WittIndex ι n → ℝ} {T : Finset (WittIndex ι n)}
variable (p G V T) in
def integral : ((ι → WittVector p K) × (WittIndex ι n → (ι → WittVector p K)) →₀ K) →ₗ[K] K :=
  linearCombination K fun x => eval K n x.1 G * ∏ β ∈ T, eval K n (x.2 β) (V β)
variable (c δ k T) in
structure IsPairingMeasure (μ : (ι → WittVector p K) × (WittIndex ι n → (ι → WittVector p K)) →₀ K) : Prop where
  le_sum {G : JetRing K ι n} {V : WittIndex ι n → JetRing K ι n} {a : WittIndex ι n → ℝ} {θ : ℝ}
      {w : (ι → WittVector p K)} {θ' : WittIndex ι n → ℝ}
      (hG : G ∈ supportedWeightLE p K T c) (hV : ∀ β, V β ∈ supportedWeightLE p K (Iic β) (k β))
      (sign : 0 ≤ a ∨ w = 0) (abs_le : ∀ β, |a β| ≤ 1)
      (order : G ∈ vanishingOrderGE w (a * (normalizedWeight p (ι := ι) (n := n) 1)) θ)
      (order' : ∀ β, V β ∈ vanishingOrderGE w (a * (normalizedWeight p (ι := ι) (n := n) 1)) (θ' β))
      (integral_ne : integral p G V T μ ≠ 0) :
    θ ≤ ∑ β ∈ T, (a β * k β + δ - θ' β)
  integral_eq {G : JetRing K ι n} {V : WittIndex ι n → JetRing K ι n}
      (hG : G ∈ supportedWeightLE p K T c) (hV : ∀ β, V β ∈ supportedWeightLE p K (Iic β) (k β))
      (order : ∀ β, ∀ E ∈ (V β).support, k β - δ < E.weight (normalizedWeight p (ι := ι) (n := n) 1)) :
    integral p G V T μ = integral p G V T (single (0, (lastPoint p ·)) 1)
variable (ν) in
theorem exists_integral_eq_axisPairing (mem : β ∈ T) (μ) : ∃ μ', ∀ G V,
    integral p G V T μ' = integral p (axisPairing ν β G (V β)) V (T.erase β) μ := by
  choose u eval_u using fun (ξ : (ι → WittVector p K)) s =>
    exists_eval_eq (p := p) ((eval K n ξ).comp (substitute β s))
  let spread (x : (ι → WittVector p K) × (WittIndex ι n → (ι → WittVector p K))) := ν.mapDomain fun s =>
    (u x.1 s.1, Function.update x.2 β (u x.1 s.2))
  refine ⟨μ.linearCombination K spread, fun G V => ?_⟩
  have value (x) : integral p G V T (spread x) =
      eval K n x.1 (axisPairing ν β G (V β)) * ∏ γ ∈ T.erase β, eval K n (x.2 γ) (V γ) := by
    simp only [integral, spread, Finsupp.linearCombination_mapDomain, Function.comp_def,
      Function.apply_update fun γ η => eval K n η (V γ), Finset.prod_update_of_mem mem]
    simp [axisPairing_apply, eval_u, Finsupp.linearCombination_apply, Finsupp.sum,
      Finset.sum_mul, mul_assoc, Finset.sdiff_singleton_eq_erase]
  simp only [Finsupp.apply_linearCombination, Function.comp_def, value]
  rfl
variable [CharP K p]
variable (K) in
theorem exists_isPairingMeasure [Infinite K] {k : WittIndex ι n → ℕ} {a δ : ℕ}
    (lt : ∀ β, k β < p ^ (a + 1)) (dvd : p ^ a ∣ δ)
    (lower : IsLowerSet (T : Set (WittIndex ι n))) (le : ∀ β, c + T.card * δ ≤ k β) :
    ∃ μ : (ι → WittVector p K) × (WittIndex ι n → (ι → WittVector p K)) →₀ K, IsPairingMeasure c δ (k ·) T μ := by
  induction T using Finset.eraseInduction generalizing c with | _ T ih => ?_
  obtain rfl | nonempty := T.eq_empty_or_nonempty
  ·
    refine ⟨single (0, (lastPoint p ·)) 1, fun hG _ _ _ order _ ne => ?_, fun _ _ _ => rfl⟩
    obtain ⟨g, rfl⟩ : ∃ g, C g = _ := by simpa [Algebra.mem_bot] using hG.1
    simpa using mem_weightGE.1 order 0 (by simpa [integral] using ne)
  obtain ⟨β, max⟩ := T.exists_maximal nonempty
  have lower_erase : IsLowerSet (T.erase β : Set (WittIndex ι n)) := by
    simpa using lower.erase fun _ mem ge => max.eq_of_ge mem ge
  have le_erase (γ) : c + δ + (T.erase β).card * δ ≤ k γ := by
    simpa [← T.card_erase_add_one max.1, add_mul, add_comm, add_assoc] using le γ
  obtain ⟨μ, hμ : IsPairingMeasure (c + δ) δ (k ·) (T.erase β) μ⟩ :=
    ih β max.1 lower_erase le_erase
  obtain ⟨ν, hν : IsNearlyApolar ν (k β) δ ((normalizedWeight p (ι := ι) (n := n) 1) β)⟩ := exists_isNearlyApolar K (lt β) dvd β
  obtain ⟨μ', spread⟩ := exists_integral_eq_axisPairing ν max.1 μ
  have light : c ≤ k β - δ := le_sub_iff_add_le.2 ((le_erase β).trans' (by simp [mul_nonneg]))
  have top : supportedWeightLE p K T c ≤ supportedWeightLE p K (Ioi β)ᶜ (k β - δ) :=
    inf_le_inf (supported_mono fun _ => max.not_gt) (weightLE_mono light)
  have low {G V} (hG : G ∈ supportedWeightLE p K T c)
      (hV : V ∈ supportedWeightLE p K (Iic β) (k β)) :
      axisPairing ν β G V ∈ supportedWeightLE p K (T.erase β) (c + δ) :=
    ⟨T.coe_erase β ▸ axisPairing_mem_supported hG.1 (supported_mono (lower.Iic_subset max.1) hV.1),
      hν.axisPairing_mem_weightLE (top hG) hV hG.2⟩
  refine ⟨μ', fun {G V a θ w θ'} hG hV sign abs_le order order' ne => ?order,
    fun {G V} hG hV high => ?value⟩
  case order =>
    have paired : axisPairing ν β G (V β) ∈
        vanishingOrderGE w (a * (normalizedWeight p (ι := ι) (n := n) 1)) (θ + θ' β - (a β * k β + δ)) :=
      hν.axisPairing_mem_vanishingOrderGE (top hG) (hV β) sign (abs_le β) order (order' β)
    have others : θ + θ' β - (a β * k β + δ) ≤ ∑ γ ∈ T.erase β, (a γ * k γ + δ - θ' γ) :=
      hμ.le_sum (low hG (hV β)) hV sign abs_le paired order' (spread G V ▸ ne)
    rw [← T.add_sum_erase _ max.1]
    linarith
  case value =>
    have origin : eval K n (0 : (ι → WittVector p K)) (axisPairing ν β G (V β)) =
        eval K n (0 : (ι → WittVector p K)) G * eval K n (lastPoint p β : (ι → WittVector p K)) (V β) :=
      hν.eval_zero_axisPairing (top hG) (hV β) (high β)
    rw [spread, hμ.integral_eq (low hG (hV β)) hV high]
    simp only [integral, Finsupp.linearCombination_single, origin, ← T.mul_prod_erase _ max.1,
      mul_assoc]
end WittJet
end
end
