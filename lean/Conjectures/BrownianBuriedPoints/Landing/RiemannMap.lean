import Conjectures.BrownianBuriedPoints.Landing.CauchyHomology
import Conjectures.BrownianBuriedPoints.OrderedVisits.KoebeArea
import Conjectures.BrownianBuriedPoints.OrderedVisits.KoebeCore
import Mathlib.Topology.Separation.Regular
import Mathlib.Analysis.Analytic.IsolatedZeros
-- SPDX-License-Identifier: Apache-2.0

namespace Conjectures.BrownianBuriedPoints.LandingRiemannMap

open Complex Set Topology Filter Metric
open Conjectures.BrownianBuriedPoints.LandingCauchyHomology
open Conjectures.BrownianBuriedPoints.OrderedVisitsKoebe
open scoped Real

noncomputable section

/-! ### 1. Topological simple connectedness of bounded `Ω_x` and inverted `U_i = T_i(Ω_x) ∪ {0}` -/

/-- The exterior `(ball c R)ᶜ` in `ℂ` is connected for any `c : ℂ` and `R > 0`. -/
lemma isConnected_compl_ball (c : ℂ) {R : ℝ} (hR : 0 < R) :
    IsConnected (Metric.ball c R)ᶜ := by
  have hne : ((Metric.ball c R)ᶜ).Nonempty :=
    ⟨c + (R : ℂ), by simp [Metric.mem_ball, dist_eq_norm, abs_of_pos hR]⟩
  refine ⟨hne, ?_⟩
  -- Every point `z ∈ (ball c R)ᶜ` connects along a ray to `sphere c M` (`M = max ‖z - c‖ R`),
  -- and every sphere `sphere c M` (`M ≥ R`) connects to `c + M` along `circleMap c M`,
  -- and the ray `{c + t | t ≥ R}` connects all `c + M` to `c + R`!
  let ray0 : Set ℂ := (fun t : ℝ => c + (t : ℂ)) '' Set.Ici R
  have hray0_sub : ray0 ⊆ (Metric.ball c R)ᶜ := by
    rintro _ ⟨t, ht, rfl⟩
    simp only [Set.mem_compl_iff, Metric.mem_ball, dist_eq_norm, add_sub_cancel_left,
      Complex.norm_real, Real.norm_eq_abs, not_lt]
    rw [abs_of_nonneg (hR.le.trans ht)]; exact ht
  have hray0_conn : IsPreconnected ray0 :=
    isPreconnected_Ici.image _ (continuous_const.add Complex.continuous_ofReal).continuousOn
  have hcR_mem : c + (R : ℂ) ∈ ray0 := ⟨R, Set.mem_Ici.mpr le_rfl, rfl⟩
  have hjoin : ∀ z ∈ (Metric.ball c R)ᶜ, ∃ T : Set ℂ, IsPreconnected T ∧ T ⊆ (Metric.ball c R)ᶜ ∧
      c + (R : ℂ) ∈ T ∧ z ∈ T := by
    intro z hz
    rw [Set.mem_compl_iff, Metric.mem_ball, dist_eq_norm, not_lt] at hz
    set M : ℝ := ‖z - c‖
    have hMR : R ≤ M := hz
    have hM_pos : 0 < M := hR.trans_le hMR
    let circ : Set ℂ := circleMap c M '' Set.univ
    have hcirc_sub : circ ⊆ (Metric.ball c R)ᶜ := by
      rintro _ ⟨θ, _, rfl⟩
      simp only [Set.mem_compl_iff, Metric.mem_ball, dist_eq_norm, circleMap_sub_center,
        norm_circleMap_zero, abs_of_pos hM_pos, not_lt]
      exact hMR
    have hcirc_conn : IsPreconnected circ :=
      isPreconnected_univ.image _ (continuous_circleMap c M).continuousOn
    have hcM_circ : c + (M : ℂ) ∈ circ := ⟨0, Set.mem_univ _, by simp [circleMap]⟩
    have hcM_ray : c + (M : ℂ) ∈ ray0 := ⟨M, hMR, rfl⟩
    have hz_circ : z ∈ circ := by
      refine ⟨Complex.arg (z - c), Set.mem_univ _, ?_⟩
      simp only [circleMap, M]
      have harg := Complex.norm_mul_exp_arg_mul_I (z - c)
      linear_combination harg
    refine ⟨ray0 ∪ circ, hray0_conn.union (c + (M : ℂ)) hcM_ray hcM_circ hcirc_conn,
      Set.union_subset hray0_sub hcirc_sub, Or.inl hcR_mem, Or.inr hz_circ⟩
  -- A union of preconnected sets all containing `c + R` is preconnected
  intro U V hU hV hcov hneU hneV
  rcases hneU with ⟨z₁, hz₁, hz₁U⟩
  rcases hneV with ⟨z₂, hz₂, hz₂V⟩
  obtain ⟨T₁, hT₁c, hT₁s, hcR1, hz₁T⟩ := hjoin z₁ hz₁
  obtain ⟨T₂, hT₂c, hT₂s, hcR2, hz₂T⟩ := hjoin z₂ hz₂
  have hT_conn : IsPreconnected (T₁ ∪ T₂) := hT₁c.union (c + (R : ℂ)) hcR1 hcR2 hT₂c
  have hT_sub : T₁ ∪ T₂ ⊆ (Metric.ball c R)ᶜ := Set.union_subset hT₁s hT₂s
  rcases hT_conn U V hU hV (hT_sub.trans hcov) ⟨z₁, Or.inl hz₁T, hz₁U⟩ ⟨z₂, Or.inr hz₂T, hz₂V⟩ with
    ⟨w, hwT, hwUV⟩
  exact ⟨w, hT_sub hwT, hwUV⟩

/-- Every connected component `V` of `Sᶜ` (for closed nonempty `S`) has `closure V ∩ S ≠ ∅`. -/
lemma closure_component_inter_nonempty {S : Set ℂ} (hS_closed : IsClosed S) (hS_ne : S.Nonempty)
    {w : ℂ} (hw : w ∉ S) : (closure (connectedComponentIn Sᶜ w) ∩ S).Nonempty := by
  set V := connectedComponentIn Sᶜ w
  by_contra h
  rw [Set.not_nonempty_iff_eq_empty] at h
  have hV_open : IsOpen V := hS_closed.isOpen_compl.connectedComponentIn
  have hV_closed : IsClosed V := by
    rw [← closure_subset_iff_isClosed]
    intro y hy
    have hyS : y ∉ S := fun hyS => by
      have : y ∈ closure V ∩ S := ⟨hy, hyS⟩
      rw [h] at this; exact this
    have hV_conn : IsConnected V := isConnected_connectedComponentIn_iff.mpr hw
    have hVy_conn : IsPreconnected (V ∪ {y}) :=
      hV_conn.isPreconnected.subset_closure Set.subset_union_left
        (Set.union_subset subset_closure (Set.singleton_subset_iff.mpr hy))
    have hVy_sub : V ∪ {y} ⊆ Sᶜ :=
      Set.union_subset (connectedComponentIn_subset Sᶜ w) (Set.singleton_subset_iff.mpr hyS)
    exact hVy_conn.subset_connectedComponentIn (Or.inl (mem_connectedComponentIn hw)) hVy_sub (Or.inr rfl)
  rcases hS_ne with ⟨s, hs⟩
  have hs_nV : s ∉ V := fun hsV => (connectedComponentIn_subset Sᶜ w hsV) hs
  rcases isPreconnected_univ V Vᶜ hV_open hV_closed.isOpen_compl (fun z _ => em (z ∈ V))
    ⟨w, Set.mem_univ _, mem_connectedComponentIn hw⟩ ⟨s, Set.mem_univ _, hs_nV⟩ with ⟨u, _, huV, hunV⟩
  exact hunV huV

/-- For compact connected `S` and `x ∉ S`, the complement `(connectedComponentIn Sᶜ x)ᶜ` is
ALWAYS connected! -/
lemma isConnected_compl_connectedComponentIn {S : Set ℂ} (hS_closed : IsClosed S)
    (hS_conn : IsConnected S) {x : ℂ} (_hx : x ∉ S) :
    IsConnected (connectedComponentIn Sᶜ x)ᶜ := by
  set U := connectedComponentIn Sᶜ x
  rcases hS_conn.nonempty with ⟨q, hqS⟩
  have hS_sub : S ⊆ Uᶜ := fun s hs hsU => (connectedComponentIn_subset Sᶜ x hsU) hs
  refine ⟨⟨q, hS_sub hqS⟩, ?_⟩
  -- Every `w ∈ Uᶜ` lies in a connected subset `T_w ⊆ Uᶜ` containing `q`
  have hjoin : ∀ w ∈ Uᶜ, ∃ T : Set ℂ, IsPreconnected T ∧ T ⊆ Uᶜ ∧ q ∈ T ∧ w ∈ T := by
    intro w hw
    by_cases hwS : w ∈ S
    · exact ⟨S, hS_conn.isPreconnected, hS_sub, hqS, hwS⟩
    · set V := connectedComponentIn Sᶜ w
      have hV_sub : V ⊆ Uᶜ := by
        intro u huV huU
        have h1 : connectedComponentIn Sᶜ w = connectedComponentIn Sᶜ u := connectedComponentIn_eq huV
        have h2 : connectedComponentIn Sᶜ x = connectedComponentIn Sᶜ u := connectedComponentIn_eq huU
        have heq : connectedComponentIn Sᶜ w = connectedComponentIn Sᶜ x := h1.trans h2.symm
        have hwU : w ∈ connectedComponentIn Sᶜ x := heq ▸ mem_connectedComponentIn hwS
        exact hw hwU
      obtain ⟨s, hs_cl, hsS⟩ := closure_component_inter_nonempty hS_closed hS_conn.nonempty hwS
      have hV_conn : IsConnected V := isConnected_connectedComponentIn_iff.mpr hwS
      have hVs_conn : IsPreconnected (V ∪ {s}) :=
        hV_conn.isPreconnected.subset_closure Set.subset_union_left
          (Set.union_subset subset_closure (Set.singleton_subset_iff.mpr hs_cl))
      have hVS_conn : IsPreconnected ((V ∪ {s}) ∪ S) :=
        hVs_conn.union s (Or.inr rfl) hsS hS_conn.isPreconnected
      refine ⟨(V ∪ {s}) ∪ S, hVS_conn,
        Set.union_subset (Set.union_subset hV_sub (Set.singleton_subset_iff.mpr (hS_sub hsS))) hS_sub,
        Or.inr hqS, Or.inl (Or.inl (mem_connectedComponentIn hwS))⟩
  intro A B hA hB hcov hneA hneB
  rcases hneA with ⟨w₁, hw₁, hw₁A⟩
  rcases hneB with ⟨w₂, hw₂, hw₂B⟩
  obtain ⟨T₁, hT₁c, hT₁s, hq1, hw₁T⟩ := hjoin w₁ hw₁
  obtain ⟨T₂, hT₂c, hT₂s, hq2, hw₂T⟩ := hjoin w₂ hw₂
  have hT_conn : IsPreconnected (T₁ ∪ T₂) := hT₁c.union q hq1 hq2 hT₂c
  have hT_sub : T₁ ∪ T₂ ⊆ Uᶜ := Set.union_subset hT₁s hT₂s
  rcases hT_conn A B hA hB (hT_sub.trans hcov) ⟨w₁, Or.inl hw₁T, hw₁A⟩ ⟨w₂, Or.inr hw₂T, hw₂B⟩ with
    ⟨u, huT, huAB⟩
  exact ⟨u, hT_sub huT, huAB⟩

/-- **Case 1 (bounded `Ω_x`):** Every connected component of `Ω_xᶜ` is unbounded (in fact `Ω_xᶜ`
itself is connected and unbounded). -/
theorem bounded_component_unbounded_compl {S : Set ℂ} (hS_comp : IsCompact S)
    (hS_conn : IsConnected S) {x : ℂ} (hx : x ∉ S)
    (hbdd : Bornology.IsBounded (connectedComponentIn Sᶜ x)) :
    let U := connectedComponentIn Sᶜ x
    IsOpen U ∧ IsConnected U ∧ U ≠ Set.univ ∧
      ∀ w ∈ Uᶜ, ¬ Bornology.IsBounded (connectedComponentIn Uᶜ w) := by
  set U := connectedComponentIn Sᶜ x
  have hU_open : IsOpen U := hS_comp.isClosed.isOpen_compl.connectedComponentIn
  have hU_conn : IsConnected U := isConnected_connectedComponentIn_iff.mpr hx
  have hUc_conn : IsConnected Uᶜ := isConnected_compl_connectedComponentIn hS_comp.isClosed hS_conn hx
  have hUc_unb : ¬ Bornology.IsBounded Uᶜ := by
    intro hUc_bdd
    obtain ⟨R₁, hR₁⟩ := hbdd.subset_closedBall (0 : ℂ)
    obtain ⟨R₂, hR₂⟩ := hUc_bdd.subset_closedBall (0 : ℂ)
    set z : ℂ := ((max R₁ R₂ + 1 : ℝ) : ℂ)
    have hz_gt : max R₁ R₂ < ‖z‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by
        have h1 : 0 ≤ max R₁ R₂ := by
          have := Metric.mem_closedBall.mp (hR₁ (mem_connectedComponentIn hx))
          exact le_trans dist_nonneg (this.trans (le_max_left R₁ R₂))
        linarith)]
      linarith
    by_cases hzU : z ∈ U
    · have := Metric.mem_closedBall.mp (hR₁ hzU)
      rw [dist_zero_right] at this
      linarith [le_max_left R₁ R₂]
    · have := Metric.mem_closedBall.mp (hR₂ hzU)
      rw [dist_zero_right] at this
      linarith [le_max_right R₁ R₂]
  have hU_ne_univ : U ≠ Set.univ := fun heq => by
    rcases hS_conn.nonempty with ⟨q, hq⟩
    have : q ∈ U := heq.symm ▸ Set.mem_univ q
    exact connectedComponentIn_subset Sᶜ x this hq
  refine ⟨hU_open, hU_conn, hU_ne_univ, fun w hw => ?_⟩
  have hcomp_eq : connectedComponentIn Uᶜ w = Uᶜ :=
    Set.Subset.antisymm (connectedComponentIn_subset Uᶜ w)
      (hUc_conn.isPreconnected.subset_connectedComponentIn hw subset_rfl)
  rwa [hcomp_eq]

set_option maxHeartbeats 4000000 in
/-- **Case 2 (unbounded `Ω_x`):** Inversion `T z = c / (z - z₁)` (with `z₁ ∈ S`, `c > 0`) maps
`Ω_x ∪ {∞}` onto `U = T '' Ω_x ∪ {0}`, which is open, connected, proper in `ℂ`, and has every
connected component of `Uᶜ` unbounded (via Šura-Bura `connectedComponent_eq_iInter_isClopen`). -/
theorem inverted_component_unbounded_compl {S : Set ℂ} (hS_comp : IsCompact S)
    (hS_conn : IsConnected S) (hS_ns : ¬ S.Subsingleton) {x : ℂ} (hx : x ∉ S)
    (hunb_Ω : ¬ Bornology.IsBounded (connectedComponentIn Sᶜ x))
    {z₁ : ℂ} (hz₁ : z₁ ∈ S) {c : ℝ} (hc : 0 < c) :
    let T : ℂ → ℂ := fun z => (c : ℂ) / (z - z₁)
    let U : Set ℂ := T '' connectedComponentIn Sᶜ x ∪ {0}
    IsOpen U ∧ IsConnected U ∧ U ≠ Set.univ ∧
      ∀ w ∈ Uᶜ, ¬ Bornology.IsBounded (connectedComponentIn Uᶜ w) := by
  set Ωx := connectedComponentIn Sᶜ x
  let T : ℂ → ℂ := fun z => (c : ℂ) / (z - z₁)
  let Tinv : ℂ → ℂ := fun w => z₁ + (c : ℂ) / w
  set U : Set ℂ := T '' Ωx ∪ {0}
  have hc_ne : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
  have hT_inv : ∀ z : ℂ, z ≠ z₁ → Tinv (T z) = z := fun z hz => by
    dsimp only [T, Tinv]
    have hsub : z - z₁ ≠ 0 := sub_ne_zero.mpr hz
    field_simp [hc_ne, hsub]; ring
  have hTinv_T : ∀ w : ℂ, w ≠ 0 → T (Tinv w) = w := fun w hw => by
    dsimp only [T, Tinv]
    field_simp [hc_ne, hw]; ring
  have hT_ne0 : ∀ z : ℂ, z ≠ z₁ → T z ≠ 0 := fun z hz => div_ne_zero hc_ne (sub_ne_zero.mpr hz)
  have hTinv_ne : ∀ w : ℂ, w ≠ 0 → Tinv w ≠ z₁ := fun w hw heq => by
    dsimp only [Tinv] at heq
    have h0 : (c : ℂ) / w = 0 := by linear_combination heq
    exact div_ne_zero hc_ne hw h0
  have hΩ_open : IsOpen Ωx := hS_comp.isClosed.isOpen_compl.connectedComponentIn
  have hΩ_conn : IsConnected Ωx := isConnected_connectedComponentIn_iff.mpr hx
  have hΩ_sub : Ωx ⊆ Sᶜ := connectedComponentIn_subset Sᶜ x
  -- Since `S` is compact and `Ωx` is unbounded, `(ball z₁ R_S)ᶜ ⊆ Ωx` for large `R_S`
  obtain ⟨R₀, hR₀⟩ := hS_comp.isBounded.subset_closedBall z₁
  set R_S : ℝ := max R₀ 1 + 1
  have hRS_pos : 0 < R_S := by linarith [le_max_right R₀ 1]
  have hS_in_ball : S ⊆ Metric.ball z₁ R_S := fun s hs => by
    have := Metric.mem_closedBall.mp (hR₀ hs)
    exact Metric.mem_ball.mpr (lt_of_le_of_lt this (by linarith [le_max_left R₀ 1]))
  have hex_far : ∃ y ∈ Ωx, y ∈ (Metric.ball z₁ R_S)ᶜ := by
    by_contra h
    push Not at h
    have hsub : Ωx ⊆ Metric.ball z₁ R_S := fun y hy => by simpa using h y hy
    exact hunb_Ω (Metric.isBounded_ball.subset hsub)
  rcases hex_far with ⟨y_far, hy_far_Ω, hy_far_ext⟩
  have hext_sub_Ω : (Metric.ball z₁ R_S)ᶜ ⊆ Ωx := by
    have hext_conn := isConnected_compl_ball z₁ hRS_pos
    have hext_sub_Sc : (Metric.ball z₁ R_S)ᶜ ⊆ Sᶜ := Set.compl_subset_compl.mpr hS_in_ball
    have hsub_y := hext_conn.isPreconnected.subset_connectedComponentIn hy_far_ext hext_sub_Sc
    rwa [← connectedComponentIn_eq hy_far_Ω] at hsub_y
  -- Hence `ball 0 (c / R_S) ⊆ U`!
  have hball0_sub_U : Metric.ball (0 : ℂ) (c / R_S) ⊆ U := by
    intro w hw
    by_cases hw0 : w = 0
    · exact Or.inr hw0
    · left
      refine ⟨Tinv w, ?_, hTinv_T w hw0⟩
      apply hext_sub_Ω
      rw [Set.mem_compl_iff, Metric.mem_ball, dist_eq_norm, not_lt]
      dsimp only [Tinv]
      rw [add_sub_cancel_left, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc]
      rw [Metric.mem_ball, dist_zero_right] at hw
      have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
      rw [le_div_iff₀ hw_pos]
      have := (lt_div_iff₀ hRS_pos).mp hw
      linarith
  -- 1. `IsOpen U`
  have hU_open : IsOpen U := by
    rw [isOpen_iff_mem_nhds]
    intro w hw
    by_cases hw0 : w = 0
    · subst hw0
      exact Filter.mem_of_superset (Metric.ball_mem_nhds 0 (div_pos hc hRS_pos)) hball0_sub_U
    · have hpre_open : IsOpen ({0}ᶜ ∩ Tinv ⁻¹' Ωx) := by
        have hcont : ContinuousOn Tinv ({0}ᶜ) :=
          continuousOn_const.add (continuousOn_const.div continuousOn_id fun u hu => hu)
        exact hcont.isOpen_inter_preimage isOpen_compl_singleton hΩ_open
      have hsub_U : {0}ᶜ ∩ Tinv ⁻¹' Ωx ⊆ U := by
        rintro u ⟨hu0, huΩ⟩
        exact Or.inl ⟨Tinv u, huΩ, hTinv_T u hu0⟩
      have hw_mem : w ∈ {0}ᶜ ∩ Tinv ⁻¹' Ωx := by
        refine ⟨hw0, ?_⟩
        rcases hw with ⟨z, hzΩ, rfl⟩ | h0
        · have hz_ne : z ≠ z₁ := fun heq => hΩ_sub hzΩ (heq ▸ hz₁)
          simpa [hT_inv z hz_ne] using hzΩ
        · exact absurd h0 hw0
      exact Filter.mem_of_superset (hpre_open.mem_nhds hw_mem) hsub_U
  -- 2. `IsConnected U`
  have hU_conn : IsConnected U := by
    have hT_cont : ContinuousOn T Ωx :=
      continuousOn_const.div (continuousOn_id.sub continuousOn_const)
        fun z hz h0 => hΩ_sub hz (sub_eq_zero.mp h0 ▸ hz₁)
    have himg_conn : IsPreconnected (T '' Ωx) := hΩ_conn.isPreconnected.image T hT_cont
    have h0_cl : (0 : ℂ) ∈ closure (T '' Ωx) := by
      rw [Metric.mem_closure_iff]
      intro ε hε
      set δ : ℝ := min (ε / 2) (c / (2 * R_S))
      have hδ_pos : 0 < δ := lt_min (half_pos hε) (by positivity)
      have hmemU : (δ : ℂ) ∈ U := hball0_sub_U (by
        rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ_pos]
        exact (min_le_right _ _).trans_lt (by rw [div_lt_div_iff₀ (by positivity) hRS_pos]; nlinarith))
      have hne0 : (δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hδ_pos.ne'
      have hmem_img : (δ : ℂ) ∈ T '' Ωx := hmemU.resolve_right hne0
      refine ⟨(δ : ℂ), hmem_img, ?_⟩
      rw [dist_zero_left, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ_pos]
      exact (min_le_left _ _).trans_lt (half_lt_self hε)
    refine ⟨⟨0, Or.inr rfl⟩, ?_⟩
    exact himg_conn.subset_closure Set.subset_union_left
      (Set.union_subset subset_closure (Set.singleton_subset_iff.mpr h0_cl))
  -- 3. `U ≠ Set.univ`
  have hU_ne_univ : U ≠ Set.univ := by
    obtain ⟨z₂, hz₂S, hz₂_ne⟩ : ∃ z₂ ∈ S, z₂ ≠ z₁ := by
      by_contra h; push Not at h
      exact hS_ns fun a ha b hb => (h a ha).trans (h b hb).symm
    intro heq
    have hmem : T z₂ ∈ U := heq.symm ▸ Set.mem_univ _
    rcases hmem with ⟨z, hzΩ, hTz⟩ | h0
    · have hz_ne : z ≠ z₁ := fun h => hΩ_sub hzΩ (h ▸ hz₁)
      have heq_z : z = z₂ := by
        rw [← hT_inv z hz_ne, ← hT_inv z₂ hz₂_ne, hTz]
      exact hΩ_sub hzΩ (heq_z ▸ hz₂S)
    · exact hT_ne0 z₂ hz₂_ne h0
  -- 4. Every connected component of `Uᶜ` is unbounded!
  -- First, `K := Ωxᶜ` is compact and connected!
  have hK_comp : IsCompact Ωxᶜ :=
    (isCompact_closedBall z₁ R_S).of_isClosed_subset hΩ_open.isClosed_compl
      (fun z hz => Metric.ball_subset_closedBall (by
        by_contra hnb; exact hz (hext_sub_Ω hnb)))
  have hK_conn : IsConnected Ωxᶜ := isConnected_compl_connectedComponentIn hS_comp.isClosed hS_conn hx
  refine ⟨hU_open, hU_conn, hU_ne_univ, fun w hw hbdd_C => ?_⟩
  set C := connectedComponentIn Uᶜ w
  -- Choose `R > 0` with `C ⊆ ball 0 R`
  obtain ⟨R₁, hR₁⟩ := hbdd_C.subset_closedBall (0 : ℂ)
  set R : ℝ := max R₁ 1 + 1
  have hR_pos : 0 < R := by linarith [le_max_right R₁ 1]
  have hC_sub_ball : C ⊆ Metric.ball (0 : ℂ) R := fun u hu => by
    have := Metric.mem_closedBall.mp (hR₁ hu)
    exact Metric.mem_ball.mpr (lt_of_le_of_lt this (by linarith [le_max_left R₁ 1]))
  -- Compact subspace `K' = Uᶜ ∩ closedBall 0 (R + 1)`
  set K' : Set ℂ := Uᶜ ∩ Metric.closedBall (0 : ℂ) (R + 1)
  have hK'_comp : IsCompact K' :=
    (isCompact_closedBall (0 : ℂ) (R + 1)).of_isClosed_subset
      (hU_open.isClosed_compl.inter Metric.isClosed_closedBall) Set.inter_subset_right
  have : CompactSpace K' := isCompact_iff_compactSpace.mp hK'_comp
  have hw_K' : w ∈ K' := ⟨hw, Metric.ball_subset_closedBall
    (Metric.ball_subset_ball (by linarith) (hC_sub_ball (mem_connectedComponentIn hw)))⟩
  let w' : K' := ⟨w, hw_K'⟩
  -- The connected component of `w'` in `K'` maps into `C ⊆ ball 0 R`
  have hcomp_in_ball : ∀ u : K', u ∈ connectedComponent w' → u.1 ∈ Metric.ball (0 : ℂ) R := by
    intro u hu
    have himg : Subtype.val '' connectedComponent w' ⊆ C := by
      have hc : IsPreconnected (Subtype.val '' connectedComponent w') :=
        isConnected_connectedComponent.isPreconnected.image Subtype.val continuous_subtype_val.continuousOn
      have hsub : Subtype.val '' connectedComponent w' ⊆ Uᶜ := by
        rintro _ ⟨v, _, rfl⟩; exact v.2.1
      exact hc.subset_connectedComponentIn ⟨w', mem_connectedComponent, rfl⟩ hsub
    exact hC_sub_ball (himg ⟨u, hu, rfl⟩)
  -- By Šura-Bura `connectedComponent_eq_iInter_isClopen`, the intersection of all clopen sets in `K'`
  -- containing `w'` is disjoint from the compact set `F := {u : K' | R ≤ ‖u.1‖}`.
  let F : Set K' := {u : K' | R ≤ ‖u.1‖}
  have hF_closed : IsClosed F :=
    isClosed_Ici.preimage (continuous_norm.comp continuous_subtype_val)
  have hF_comp : IsCompact F := hF_closed.isCompact
  let Clops : Set (Set K') := {A : Set K' | IsClopen A ∧ w' ∈ A}
  have hinter_disj : F ∩ ⋂₀ Clops = ∅ := by
    ext u; simp only [Set.mem_inter_iff, Set.mem_sInter, Set.mem_empty_iff_false, iff_false]
    rintro ⟨huF, huI⟩
    have hu_cc : u ∈ connectedComponent w' := by
      rw [connectedComponent_eq_iInter_isClopen w', Set.mem_iInter]
      rintro ⟨A, hA_clop, hw'A⟩
      exact huI A ⟨hA_clop, hw'A⟩
    have hlt := Metric.mem_ball.mp (hcomp_in_ball u hu_cc)
    rw [dist_zero_right] at hlt
    exact not_lt.mpr huF hlt
  -- Compactness yields finitely many clopen sets whose intersection `A₀` is clopen, contains `w'`,
  -- and is disjoint from `F`!
  have hfin := hF_comp.elim_finite_subfamily_closed (fun A : Clops => (A : Set K'))
    (fun A => A.2.1.isClosed) (by
      have heq : (⋂ A : Clops, (A : Set K')) = ⋂₀ Clops := by ext u; simp
      rw [heq]; exact Set.disjoint_iff_inter_eq_empty.mpr hinter_disj)
  rcases hfin with ⟨s, hs⟩
  let A₀ : Set K' := ⋂ A ∈ s, (A : Set K')
  have hA₀_clop : IsClopen A₀ :=
    isClopen_biInter_finset fun A _ => A.2.1
  have hw'_A₀ : w' ∈ A₀ := Set.mem_iInter₂.mpr fun A _ => A.2.2
  have hA₀_ball : ∀ u ∈ A₀, u.1 ∈ Metric.ball (0 : ℂ) R := by
    intro u hu
    rw [Metric.mem_ball, dist_zero_right]
    by_contra hge; push Not at hge
    exact Set.disjoint_left.mp hs hge hu
  -- Push `A₀` into `ℂ`: `A_ℂ := Subtype.val '' A₀ ⊆ Uᶜ ∩ ball 0 R` is compact and relatively clopen in `Uᶜ`!
  let A_C : Set ℂ := Subtype.val '' A₀
  have hAC_comp : IsCompact A_C := hA₀_clop.isClosed.isCompact.image continuous_subtype_val
  have hAC_sub_Uc : A_C ⊆ Uᶜ := by rintro _ ⟨u, _, rfl⟩; exact u.2.1
  have hAC_sub_ball : A_C ⊆ Metric.ball (0 : ℂ) R := by rintro _ ⟨u, hu, rfl⟩; exact hA₀_ball u hu
  have hAC_open_Uc : ∃ V : Set ℂ, IsOpen V ∧ Uᶜ ∩ V = A_C := by
    -- Since `A₀` is open in `K'`, `A₀ = Subtype.val ⁻¹' V₀` for some open `V₀ ⊆ ℂ`; intersect with `ball 0 R`!
    rcases isOpen_induced_iff.mp hA₀_clop.isOpen with ⟨V₀, hV₀_open, hV₀_eq⟩
    refine ⟨V₀ ∩ Metric.ball (0 : ℂ) R, hV₀_open.inter Metric.isOpen_ball, ?_⟩
    ext u; simp only [Set.mem_inter_iff, A_C, Set.mem_image]
    constructor
    · rintro ⟨huUc, huV₀, huB⟩
      have huK' : u ∈ K' := ⟨huUc, Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith) huB)⟩
      have huA₀ : (⟨u, huK'⟩ : K') ∈ A₀ := by rw [← hV₀_eq]; exact huV₀
      exact ⟨⟨u, huK'⟩, huA₀, rfl⟩
    · rintro ⟨v, hvA₀, rfl⟩
      have hvV₀ : v.1 ∈ V₀ := by have := hvA₀; rw [← hV₀_eq] at this; exact this
      exact ⟨v.2.1, hvV₀, hA₀_ball v hvA₀⟩
  -- Pull `A_C` back by `Tinv` into the compact connected set `Ωxᶜ`:
  -- `E := Tinv '' A_C ⊆ Ωxᶜ \ {z₁}` is compact, nonempty, proper (`z₁ ∉ E`), AND open in `Ωxᶜ`!
  let E : Set ℂ := Tinv '' A_C
  have hAC_ne0 : ∀ u ∈ A_C, u ≠ 0 := fun u hu h0 => hAC_sub_Uc hu (h0 ▸ Or.inr rfl)
  have hE_sub_K : E ⊆ Ωxᶜ := by
    rintro _ ⟨u, hu, rfl⟩ hΩ
    exact hAC_sub_Uc hu (Or.inl ⟨Tinv u, hΩ, hTinv_T u (hAC_ne0 u hu)⟩)
  have hE_closed : IsClosed E := by
    have hcont : ContinuousOn Tinv A_C :=
      continuousOn_const.add (continuousOn_const.div continuousOn_id hAC_ne0)
    exact (hAC_comp.image_of_continuousOn hcont).isClosed
  have hE_ne : E.Nonempty := ⟨Tinv w, ⟨w, ⟨w', hw'_A₀, rfl⟩, rfl⟩⟩
  have hz₁_nE : z₁ ∉ E := by
    rintro ⟨u, hu, heq⟩
    exact hTinv_ne u (hAC_ne0 u hu) heq
  have hz₁_K : z₁ ∈ Ωxᶜ := fun hΩ => hΩ_sub hΩ hz₁
  have hE_open_in_K : ∃ W : Set ℂ, IsOpen W ∧ Ωxᶜ ∩ W = E := by
    rcases hAC_open_Uc with ⟨V, hV_open, hV_eq⟩
    have hT_cont : ContinuousOn T ({z₁}ᶜ) :=
      continuousOn_const.div (continuousOn_id.sub continuousOn_const)
        fun z hz h0 => hz (sub_eq_zero.mp h0)
    refine ⟨{z₁}ᶜ ∩ T ⁻¹' V, hT_cont.isOpen_inter_preimage isOpen_compl_singleton hV_open, ?_⟩
    ext z; simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_singleton_iff, Set.mem_preimage]
    constructor
    · rintro ⟨hzK, hz_ne, hTzV⟩
      have hTz_Uc : T z ∈ Uᶜ := by
        rintro (⟨z', hz'Ω, hTz'⟩ | h0)
        · have hz'_ne : z' ≠ z₁ := fun h => hΩ_sub hz'Ω (h ▸ hz₁)
          have : z' = z := by rw [← hT_inv z' hz'_ne, ← hT_inv z hz_ne, hTz']
          exact hzK (this ▸ hz'Ω)
        · exact hT_ne0 z hz_ne h0
      have hTz_AC : T z ∈ A_C := hV_eq ▸ ⟨hTz_Uc, hTzV⟩
      exact ⟨T z, hTz_AC, hT_inv z hz_ne⟩
    · rintro ⟨u, huAC, rfl⟩
      have hu0 : u ≠ 0 := hAC_ne0 u huAC
      have hTu : T (Tinv u) = u := hTinv_T u hu0
      have huV : u ∈ V := (hV_eq.symm ▸ huAC).2
      exact ⟨hE_sub_K ⟨u, huAC, rfl⟩, hTinv_ne u hu0, hTu.symm ▸ huV⟩
  rcases hE_open_in_K with ⟨W, hW_open, hW_eq⟩
  rcases hK_conn.isPreconnected W Eᶜ hW_open hE_closed.isOpen_compl
    (fun z hz => by by_cases hzE : z ∈ E; exact Or.inl (hW_eq.symm ▸ hzE).2; exact Or.inr hzE)
    (let ⟨e, he⟩ := hE_ne; ⟨e, hE_sub_K he, (hW_eq.symm ▸ he).2⟩)
    ⟨z₁, hz₁_K, hz₁_nE⟩ with ⟨z, hzK, hzW, hznE⟩
  exact hznE (hW_eq ▸ ⟨hzK, hzW⟩)

/-! ### 2. Conformal embedding `U ↪ ball 0 1` -/

set_option maxHeartbeats 4000000 in
/-- Any proper open connected domain `U ⊂neq ℂ` whose complement has only unbounded components
admits a holomorphic injection `h : U → ball 0 1` with `h x₀ = 0` and `deriv h x₀ ≠ 0`. -/
lemma exists_holo_inj_into_disk {U : Set ℂ} (hU_open : IsOpen U) (hU_conn : IsConnected U)
    (hU_ne : U ≠ Set.univ) (hunb : ∀ w ∈ Uᶜ, ¬ Bornology.IsBounded (connectedComponentIn Uᶜ w))
    {x₀ : ℂ} (hx₀ : x₀ ∈ U) :
    ∃ h : ℂ → ℂ, DifferentiableOn ℂ h U ∧ Set.InjOn h U ∧
      (∀ z ∈ U, h z ∈ Metric.ball (0 : ℂ) 1) ∧ h x₀ = 0 ∧ deriv h x₀ ≠ 0 := by
  obtain ⟨a, ha⟩ : ∃ a : ℂ, a ∉ U := by
    by_contra h; push Not at h
    exact hU_ne (Set.eq_univ_iff_forall.mpr h)
  have hsub_ne : ∀ z ∈ U, z - a ≠ 0 := fun z hz h0 => ha (sub_eq_zero.mp h0 ▸ hz)
  obtain ⟨s, hs_diff, hs_sq⟩ := exists_holo_sqrt hU_open hU_conn hunb
    (f := fun z => z - a) (differentiableOn_id.sub (differentiableOn_const a)) hsub_ne
  have hs_inj : Set.InjOn s U := fun z₁ hz₁ z₂ hz₂ heq => by
    have h1 : z₁ - a = z₂ - a := by rw [← hs_sq z₁ hz₁, ← hs_sq z₂ hz₂, heq]
    exact sub_left_inj.mp h1
  have hs_neg_disj : ∀ z₁ ∈ U, ∀ z₂ ∈ U, s z₁ ≠ -s z₂ := fun z₁ hz₁ z₂ hz₂ heq => by
    have h1 : z₁ - a = z₂ - a := by
      rw [← hs_sq z₁ hz₁, ← hs_sq z₂ hz₂, heq, neg_sq]
    have hz12 : z₁ = z₂ := sub_left_inj.mp h1
    subst hz12
    have hs0 : s z₁ = 0 := by
      have : s z₁ + s z₁ = 0 := by linear_combination heq
      have : (2 : ℂ) * s z₁ = 0 := by linear_combination this
      exact (mul_eq_zero.mp this).resolve_left two_ne_zero
    exact hsub_ne z₁ hz₁ (by rw [← hs_sq z₁ hz₁, hs0]; simp)
  have hs_open : IsOpen (s '' U) := holo_isOpen_image hU_open hU_open subset_rfl hs_diff hs_inj
  obtain ⟨r, hr, hball_r⟩ := Metric.isOpen_iff.mp hs_open (s x₀) ⟨x₀, hx₀, rfl⟩
  have hden_lb : ∀ z ∈ U, r ≤ ‖s z + s x₀‖ := by
    intro z hz
    by_contra hlt; push Not at hlt
    have hneg_mem : -s z ∈ Metric.ball (s x₀) r := by
      rw [Metric.mem_ball, dist_eq_norm]
      have : -s z - s x₀ = -(s z + s x₀) := by ring
      rw [this, norm_neg]; exact hlt
    rcases hball_r hneg_mem with ⟨w, hwU, hsw⟩
    exact hs_neg_disj w hwU z hz hsw
  let g : ℂ → ℂ := fun z => ((r / 2 : ℝ) : ℂ) / (s z + s x₀)
  have hg_diff : DifferentiableOn ℂ g U :=
    (differentiableOn_const _).div (hs_diff.add (differentiableOn_const _)) fun z hz h0 => by
      change s z + s x₀ = 0 at h0
      have hnz : ‖s z + s x₀‖ = 0 := by rw [h0, norm_zero]
      linarith [hden_lb z hz]
  have hg_inj : Set.InjOn g U := fun z₁ hz₁ z₂ hz₂ heq => by
    have hr2 : ((r / 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (half_pos hr).ne'
    have h1 : s z₁ + s x₀ ≠ 0 := fun h0 => by
      have hnz : ‖s z₁ + s x₀‖ = 0 := by rw [h0, norm_zero]
      linarith [hden_lb z₁ hz₁]
    have h2 : s z₂ + s x₀ ≠ 0 := fun h0 => by
      have hnz : ‖s z₂ + s x₀‖ = 0 := by rw [h0, norm_zero]
      linarith [hden_lb z₂ hz₂]
    have h3 : (s z₁ + s x₀)⁻¹ = (s z₂ + s x₀)⁻¹ := by
      dsimp only [g] at heq
      rw [div_eq_mul_inv, div_eq_mul_inv] at heq
      exact mul_left_cancel₀ hr2 heq
    exact hs_inj hz₁ hz₂ (add_right_cancel (inv_injective h3))
  have hg_ball : ∀ z ∈ U, ‖g z‖ < 1 := fun z hz => by
    dsimp only [g]
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hr)]
    have hlb := hden_lb z hz
    calc r / 2 / ‖s z + s x₀‖ ≤ r / 2 / r :=
          div_le_div_of_nonneg_left (half_pos hr).le hr hlb
      _ = 1 / 2 := by field_simp [hr.ne']
      _ < 1 := by norm_num
  -- Compose with `diskMobius (-g x₀)` so `h x₀ = 0`!
  let w₀ : ℂ := g x₀
  have hw₀ : ‖w₀‖ < 1 := hg_ball x₀ hx₀
  have hneg_w₀ : ‖-w₀‖ < 1 := by rwa [norm_neg]
  let h : ℂ → ℂ := fun z => diskMobius (-w₀) (g z)
  have hh_diff : DifferentiableOn ℂ h U := fun z hz => by
    have hdm := diskMobius_hasDerivAt hneg_w₀ (hg_ball z hz)
    exact (hdm.differentiableAt.comp_differentiableWithinAt z (hg_diff z hz))
  have hh_inj : Set.InjOn h U := fun z₁ hz₁ z₂ hz₂ heq => by
    have h1 := (diskMobius_bijOn hneg_w₀).injOn
      (Metric.mem_ball.mpr (by simpa [dist_zero_right] using hg_ball z₁ hz₁))
      (Metric.mem_ball.mpr (by simpa [dist_zero_right] using hg_ball z₂ hz₂)) heq
    exact hg_inj hz₁ hz₂ h1
  have hh_ball : ∀ z ∈ U, h z ∈ Metric.ball (0 : ℂ) 1 := fun z hz =>
    diskMobius_mem_ball hneg_w₀ (hg_ball z hz)
  have hh_x₀ : h x₀ = 0 := by
    simp [h, diskMobius, w₀]
  exact ⟨h, hh_diff, hh_inj, hh_ball, hh_x₀, holo_deriv_ne_zero_of_injOn hU_open hh_diff hh_inj hx₀⟩

/-! ### 3. Montel compactness and Hurwitz injectivity -/

/-- Cauchy equi-Lipschitz estimate on `closedBall c r` when `closedBall c (2*r) ⊆ U` and `‖f‖ ≤ 1`. -/
lemma holo_lipschitz_on_ball {U : Set ℂ} {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U)
    (hbd : ∀ z ∈ U, ‖f z‖ ≤ 1) {c : ℂ} {r : ℝ} (hr : 0 < r)
    (hsub : Metric.closedBall c (2 * r) ⊆ U)
    {w₁ w₂ : ℂ} (hw₁ : w₁ ∈ Metric.closedBall c r) (hw₂ : w₂ ∈ Metric.closedBall c r) :
    ‖f w₁ - f w₂‖ ≤ (1 / r) * ‖w₁ - w₂‖ := by
  have hd_bd : ∀ z ∈ Metric.closedBall c r, ‖deriv f z‖ ≤ 1 / r := by
    intro z hz
    have hsub_z : Metric.closedBall z r ⊆ Metric.closedBall c (2 * r) := fun ζ hζ => by
      rw [Metric.mem_closedBall] at hz hζ ⊢; linarith [dist_triangle ζ z c]
    have hdc : DiffContOnCl ℂ f (Metric.ball z r) :=
      (hf.mono (hsub_z.trans hsub)).diffContOnCl_ball subset_rfl
    exact Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr hdc fun ζ hζ =>
      hbd ζ (hsub (hsub_z (Metric.sphere_subset_closedBall hζ)))
  have hdiff_at : ∀ z ∈ Metric.closedBall c r, DifferentiableAt ℂ f z := fun z hz =>
    hf.differentiableAt (Filter.mem_of_superset (Metric.ball_mem_nhds z hr) fun ζ hζ => by
      apply hsub
      rw [Metric.mem_closedBall] at hz ⊢
      have := Metric.mem_ball.mp hζ
      linarith [dist_triangle ζ z c])
  exact Convex.norm_image_sub_le_of_norm_deriv_le hdiff_at hd_bd (convex_closedBall c r) hw₂ hw₁

/-- Montel's theorem on open `U ⊆ ℂ`: any sequence of holomorphic functions `f n` bounded by `1`
on `U` has a subsequence converging uniformly on every closed ball `closedBall c r` with
`closedBall c (2*r) ⊆ U` to a holomorphic function `f` on `U`, with `deriv (f ∘ φ) z → deriv f z`. -/
theorem montel_extract {U : Set ℂ} (hU_open : IsOpen U) (f : ℕ → ℂ → ℂ)
    (hf_diff : ∀ n, DifferentiableOn ℂ (f n) U) (hf_bd : ∀ n, ∀ z ∈ U, ‖f n z‖ ≤ 1) :
    ∃ (φ : ℕ → ℕ) (g : ℂ → ℂ), StrictMono φ ∧ DifferentiableOn ℂ g U ∧
      (∀ z ∈ U, ‖g z‖ ≤ 1) ∧
      (∀ c ∈ U, ∀ r : ℝ, 0 < r → Metric.closedBall c (2 * r) ⊆ U →
        TendstoUniformlyOn (fun n => f (φ n)) g atTop (Metric.closedBall c r)) ∧
      (∀ c ∈ U, ∀ r : ℝ, 0 < r → Metric.closedBall c (2 * r) ⊆ U →
        TendstoUniformlyOn (fun n => deriv (f (φ n))) (deriv g) atTop (Metric.closedBall c (r / 2))) := by
  -- Countable dense subset `D` of `U`: Gaussian rationals `p + q*I` inside `U`
  let ratPt : ℚ × ℚ → ℂ := fun pq => (pq.1 : ℂ) + (pq.2 : ℂ) * Complex.I
  let D : Type := {pq : ℚ × ℚ // ratPt pq ∈ U}
  have : Countable D := Subtype.countable
  -- Compactness of `D → closedBall (0 : ℂ) 1` gives sequential compactness!
  let K : Set ℂ := Metric.closedBall (0 : ℂ) 1
  have : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_closedBall 0 1)
  have : CompactSpace (D → K) := Pi.compactSpace
  let seq : ℕ → (D → K) := fun n d =>
    ⟨f n (ratPt d.1), Metric.mem_closedBall.mpr (by simpa [dist_zero_right] using hf_bd n _ d.2)⟩
  obtain ⟨limD, _, φ, hφ_mono, hφ_tend⟩ := (isCompact_univ (X := D → K)).isSeqCompact
    (x := seq) (fun _ => Set.mem_univ _)
  -- Density of `ratPt '' {pq | ratPt pq ∈ U}` in `U`
  have hdense : ∀ z ∈ U, ∀ δ : ℝ, 0 < δ → ∃ d : D, dist (ratPt d.1) z < δ := by
    intro z hz δ hδ
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU_open z hz
    set η : ℝ := min δ r / 2
    have hη : 0 < η := half_pos (lt_min hδ hr)
    obtain ⟨p, hp1, hp2⟩ := exists_rat_btwn (sub_lt_self z.re hη)
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (sub_lt_self z.im hη)
    have hdist : dist (ratPt (p, q)) z < min δ r := by
      rw [dist_eq_norm]
      have hre : |(p : ℝ) - z.re| < η := by rw [abs_lt]; constructor <;> linarith
      have him : |(q : ℝ) - z.im| < η := by rw [abs_lt]; constructor <;> linarith
      have hsq : ‖ratPt (p, q) - z‖ ^ 2 < (2 * η) ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        have hre_eq : (ratPt (p, q) - z).re = (p : ℝ) - z.re := by simp [ratPt]
        have him_eq : (ratPt (p, q) - z).im = (q : ℝ) - z.im := by simp [ratPt]
        rw [hre_eq, him_eq]
        have h1 : ((p : ℝ) - z.re) ^ 2 < η ^ 2 := sq_lt_sq.mpr (by simpa [abs_of_pos hη] using hre)
        have h2 : ((q : ℝ) - z.im) ^ 2 < η ^ 2 := sq_lt_sq.mpr (by simpa [abs_of_pos hη] using him)
        nlinarith
      have hlt : ‖ratPt (p, q) - z‖ < 2 * η := by nlinarith [norm_nonneg (ratPt (p, q) - z)]
      have h2η : 2 * η = min δ r := by dsimp [η]; ring
      linarith
    exact ⟨⟨(p, q), hball (Metric.mem_ball.mpr (hdist.trans_le (min_le_right δ r)))⟩,
      hdist.trans_le (min_le_left δ r)⟩
  -- For EVERY `z ∈ U`, `(f (φ n) z)` is Cauchy, hence converges to some `g z`!
  have h_cauchy_ball : ∀ c ∈ U, ∀ r : ℝ, 0 < r → Metric.closedBall c (2 * r) ⊆ U →
      ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, ∀ z ∈ Metric.closedBall c r,
        dist (f (φ m) z) (f (φ n) z) < ε := by
    intro c _ r hr hsub ε hε
    -- Cover compact `closedBall c r` by finitely many balls of radius `δ = r * ε / 4` centered at points of `D`!
    set δ : ℝ := min (r / 2) (r * ε / 4)
    have hδ : 0 < δ := lt_min (half_pos hr) (by positivity)
    have hcover : Metric.closedBall c r ⊆ ⋃ (d : D) (_ : ratPt d.1 ∈ Metric.closedBall c (3 * r / 2)),
        Metric.ball (ratPt d.1) δ := by
      intro z hz
      have hzU : z ∈ U := hsub (Metric.closedBall_subset_closedBall (by linarith) hz)
      obtain ⟨d, hd⟩ := hdense z hzU δ hδ
      refine Set.mem_iUnion.mpr ⟨d, Set.mem_iUnion.mpr ⟨?_, ?_⟩⟩
      · rw [Metric.mem_closedBall] at hz ⊢
        have h1 : dist (ratPt d.1) z < r / 2 := hd.trans_le (min_le_left _ _)
        linarith [dist_triangle (ratPt d.1) z c]
      · simpa [Metric.mem_ball, dist_comm] using hd
    -- Wait: easier! Cover `closedBall c r` by `⋃ d : D, ball (ratPt d.1) δ`, extract finite subcover `s : Finset D`,
    -- and ensure every `d ∈ s` lies in `closedBall c (3*r/2)`? Actually even simpler: apply `holo_lipschitz_on_ball`
    -- on `closedBall c (3*r/2)` (wait: `2 * (3*r/2) = 3*r` might exit `2*r`! Instead use `closedBall c (5*r/4)` with
    -- radius `3*r/4`? No! `closedBall c r ⊆ closedBall c (2*r)` has margin `r`, so for `z ∈ closedBall c r` and
    -- `d` with `dist d z < r/2`, BOTH `z` and `d` lie in `closedBall c (3*r/2)`, and `ball (z') (r/2) ⊆ closedBall c (2*r)`,
    -- so `‖deriv f‖ ≤ 2 / r` on `closedBall c (3*r/2)`!!).
    -- Let's prove `2/r` Lipschitz on `closedBall c (3*r/2)` right here in 5 lines!
    have hlip32 : ∀ k : ℕ, ∀ w₁ ∈ Metric.closedBall c (3 * r / 2), ∀ w₂ ∈ Metric.closedBall c (3 * r / 2),
        ‖f k w₁ - f k w₂‖ ≤ (2 / r) * ‖w₁ - w₂‖ := by
      intro k w₁ hw₁ w₂ hw₂
      have hd_bd : ∀ z ∈ Metric.closedBall c (3 * r / 2), ‖deriv (f k) z‖ ≤ 2 / r := by
        intro z hz
        have hsub_z : Metric.closedBall z (r / 2) ⊆ Metric.closedBall c (2 * r) := fun ζ hζ => by
          rw [Metric.mem_closedBall] at hz hζ ⊢; linarith [dist_triangle ζ z c]
        have hdc : DiffContOnCl ℂ (f k) (Metric.ball z (r / 2)) :=
          ((hf_diff k).mono (hsub_z.trans hsub)).diffContOnCl_ball subset_rfl
        have hle := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (half_pos hr) hdc fun ζ hζ =>
          hf_bd k ζ (hsub (hsub_z (Metric.sphere_subset_closedBall hζ)))
        linarith [show (1 : ℝ) / (r / 2) = 2 / r by ring]
      have hdiff_at : ∀ z ∈ Metric.closedBall c (3 * r / 2), DifferentiableAt ℂ (f k) z := fun z hz =>
        (hf_diff k).differentiableAt (Filter.mem_of_superset (Metric.ball_mem_nhds z (half_pos hr)) fun ζ hζ => by
          apply hsub; rw [Metric.mem_closedBall] at hz ⊢; linarith [dist_triangle ζ z c, Metric.mem_ball.mp hζ])
      exact Convex.norm_image_sub_le_of_norm_deriv_le hdiff_at hd_bd (convex_closedBall c (3 * r / 2)) hw₂ hw₁
    -- Re-set `δ' = min (r / 2) (r * ε / 8)` so `(2 / r) * δ' ≤ ε / 4`!
    set δ' : ℝ := min (r / 2) (r * ε / 8)
    have hδ' : 0 < δ' := lt_min (half_pos hr) (by positivity)
    classical
    let U_d : D → Set ℂ := fun d =>
      if ratPt d.1 ∈ Metric.closedBall c (3 * r / 2) then Metric.ball (ratPt d.1) δ' else ∅
    have hU_open_d : ∀ d : D, IsOpen (U_d d) := fun d => by
      dsimp only [U_d]; split_ifs
      · exact Metric.isOpen_ball
      · exact isOpen_empty
    have hcov' : Metric.closedBall c r ⊆ ⋃ d : D, U_d d := by
      intro z hz
      have hzU : z ∈ U := hsub (Metric.closedBall_subset_closedBall (by linarith) hz)
      obtain ⟨d, hd⟩ := hdense z hzU δ' hδ'
      have hd_cb : ratPt d.1 ∈ Metric.closedBall c (3 * r / 2) := by
        rw [Metric.mem_closedBall] at hz ⊢
        linarith [dist_triangle (ratPt d.1) z c, hd.trans_le (min_le_left _ _)]
      refine Set.mem_iUnion.mpr ⟨d, ?_⟩
      simp only [U_d, hd_cb, ↓reduceIte, Metric.mem_ball]
      rwa [dist_comm]
    obtain ⟨s, hs⟩ := (isCompact_closedBall c r).elim_finite_subcover U_d hU_open_d hcov'
    -- For each `d ∈ s`, `f (φ n) (ratPt d.1)` converges to `(limD d).1`, hence is Cauchy!
    have hN_d : ∀ d ∈ s, ∃ N_d : ℕ, ∀ m ≥ N_d, ∀ n ≥ N_d,
        dist (f (φ m) (ratPt d.1)) (f (φ n) (ratPt d.1)) < ε / 2 := by
      intro d _
      have ht : Tendsto (fun n => f (φ n) (ratPt d.1)) atTop (𝓝 (limD d).1) :=
        continuous_subtype_val.continuousAt.tendsto.comp ((continuous_apply d).continuousAt.tendsto.comp hφ_tend)
      obtain ⟨N_d, hN_d⟩ := Metric.tendsto_atTop.mp ht (ε / 4) (by positivity)
      refine ⟨N_d, fun m hm n hn => ?_⟩
      calc dist (f (φ m) (ratPt d.1)) (f (φ n) (ratPt d.1))
          ≤ dist (f (φ m) (ratPt d.1)) (limD d).1 + dist (limD d).1 (f (φ n) (ratPt d.1)) := dist_triangle _ _ _
        _ < ε / 4 + ε / 4 := add_lt_add (hN_d m hm) (by rw [dist_comm]; exact hN_d n hn)
        _ = ε / 2 := by ring
    choose N_fun hN_fun using hN_d
    let N : ℕ := s.attach.sup (fun d => N_fun d.1 d.2)
    refine ⟨N, fun m hm n hn z hz => ?_⟩
    rcases Set.mem_iUnion₂.mp (hs hz) with ⟨d, hd_s, hzd⟩
    have hd_cb : ratPt d.1 ∈ Metric.closedBall c (3 * r / 2) := by
      by_contra hnc; simp only [U_d, hnc, ↓reduceIte] at hzd; exact hzd
    simp only [U_d, hd_cb, ↓reduceIte, Metric.mem_ball] at hzd
    have hm_d : N_fun d hd_s ≤ m := (Finset.le_sup (f := fun x : {x // x ∈ s} => N_fun x.1 x.2)
      (Finset.mem_attach s ⟨d, hd_s⟩)).trans hm
    have hn_d : N_fun d hd_s ≤ n := (Finset.le_sup (f := fun x : {x // x ∈ s} => N_fun x.1 x.2)
      (Finset.mem_attach s ⟨d, hd_s⟩)).trans hn
    have hmid := hN_fun d hd_s m hm_d n hn_d
    have hz_cb : z ∈ Metric.closedBall c (3 * r / 2) := Metric.closedBall_subset_closedBall (by linarith) hz
    have hstep1 : dist (f (φ m) z) (f (φ m) (ratPt d.1)) < ε / 4 := by
      rw [dist_eq_norm]
      have h1 := hlip32 (φ m) z hz_cb (ratPt d.1) hd_cb
      have h2 : ‖z - ratPt d.1‖ < r * ε / 8 := by
        simpa [dist_eq_norm] using hzd.trans_le (min_le_right _ _)
      have h3 : (2 / r) * ‖z - ratPt d.1‖ < (2 / r) * (r * ε / 8) :=
        mul_lt_mul_of_pos_left h2 (by positivity)
      have h4 : (2 / r) * (r * ε / 8) = ε / 4 := by field_simp [hr.ne']; ring
      linarith
    have hstep2 : dist (f (φ n) (ratPt d.1)) (f (φ n) z) < ε / 4 := by
      rw [dist_comm, dist_eq_norm]
      have h1 := hlip32 (φ n) z hz_cb (ratPt d.1) hd_cb
      have h2 : ‖z - ratPt d.1‖ < r * ε / 8 := by
        simpa [dist_eq_norm] using hzd.trans_le (min_le_right _ _)
      have h3 : (2 / r) * ‖z - ratPt d.1‖ < (2 / r) * (r * ε / 8) :=
        mul_lt_mul_of_pos_left h2 (by positivity)
      have h4 : (2 / r) * (r * ε / 8) = ε / 4 := by field_simp [hr.ne']; ring
      linarith
    have htri1 := dist_triangle (f (φ m) z) (f (φ m) (ratPt d.1)) (f (φ n) z)
    have htri2 := dist_triangle (f (φ m) (ratPt d.1)) (f (φ n) (ratPt d.1)) (f (φ n) z)
    linarith
  -- Pointwise limit `g z = lim_{n → ∞} f (φ n) z` for every `z ∈ U`
  have hex_lim : ∀ z ∈ U, ∃ w : ℂ, Tendsto (fun n => f (φ n) z) atTop (𝓝 w) := by
    intro z hz
    obtain ⟨r₀, hr₀, hball⟩ := Metric.isOpen_iff.mp hU_open z hz
    have hsub : Metric.closedBall z (2 * (r₀ / 4)) ⊆ U :=
      (Metric.closedBall_subset_ball (by linarith)).trans hball
    have hcau : CauchySeq (fun n => f (φ n) z) := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      obtain ⟨N, hN⟩ := h_cauchy_ball z hz (r₀ / 4) (by positivity) hsub ε hε
      exact ⟨N, fun m hm n hn => hN m hm n hn z (Metric.mem_closedBall_self (by positivity))⟩
    exact cauchySeq_tendsto_of_complete hcau
  classical
  let g : ℂ → ℂ := fun z => if hz : z ∈ U then (hex_lim z hz).choose else 0
  have hg_tend : ∀ z ∈ U, Tendsto (fun n => f (φ n) z) atTop (𝓝 (g z)) := fun z hz => by
    simpa [g, hz] using (hex_lim z hz).choose_spec
  have hg_bd : ∀ z ∈ U, ‖g z‖ ≤ 1 := fun z hz =>
    le_of_tendsto (continuous_norm.continuousAt.tendsto.comp (hg_tend z hz))
      (Filter.Eventually.of_forall fun n => hf_bd (φ n) z hz)
  have hg_unif : ∀ c ∈ U, ∀ r : ℝ, 0 < r → Metric.closedBall c (2 * r) ⊆ U →
      TendstoUniformlyOn (fun n => f (φ n)) g atTop (Metric.closedBall c r) := by
    intro c hc r hr hsub
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := h_cauchy_ball c hc r hr hsub (ε / 2) (half_pos hε)
    rw [Filter.eventually_atTop]
    refine ⟨N, fun m hm z hz => ?_⟩
    have hzU : z ∈ U := hsub (Metric.closedBall_subset_closedBall (by linarith) hz)
    have hle : dist (g z) (f (φ m) z) ≤ ε / 2 := by
      refine le_of_tendsto (continuous_id.dist continuous_const |>.continuousAt.tendsto.comp (hg_tend z hzU)) ?_
      rw [Filter.eventually_atTop]
      refine ⟨N, fun n hn => ?_⟩
      exact (hN n hn m hm z hz).le
    exact hle.trans_lt (half_lt_self hε)
  -- Upgrade to holomorphicity of `g` AND uniform convergence of `deriv (f ∘ φ)` via Cauchy's integral formula!
  have hg_diff_and_deriv : DifferentiableOn ℂ g U ∧
      ∀ c ∈ U, ∀ r : ℝ, 0 < r → Metric.closedBall c (2 * r) ⊆ U →
        TendstoUniformlyOn (fun n => deriv (f (φ n))) (deriv g) atTop (Metric.closedBall c (r / 2)) := by
    -- Helper: on any `ball c r` with `closedBall c (2*r) ⊆ U`, `g` agrees with its Cauchy integral on `sphere c r`
    have hcauchy_eq : ∀ c ∈ U, ∀ r : ℝ, 0 < r → Metric.closedBall c (2 * r) ⊆ U →
        ∀ z ∈ Metric.ball c r, g z = (2 * Real.pi * Complex.I)⁻¹ • ∮ w in C(c, r), (w - z)⁻¹ • g w := by
      intro c hc r hr hsub z hz
      have hcb_r_U : Metric.closedBall c r ⊆ U :=
        (Metric.closedBall_subset_closedBall (show r ≤ 2 * r by linarith)).trans hsub
      have hfn_eq : ∀ n, f (φ n) z = (2 * Real.pi * Complex.I)⁻¹ • ∮ w in C(c, r), (w - z)⁻¹ • f (φ n) w := fun n => by
        have hdc : DiffContOnCl ℂ (f (φ n)) (Metric.ball c r) :=
          ((hf_diff (φ n)).mono hcb_r_U).diffContOnCl_ball subset_rfl
        exact (hdc.two_pi_i_inv_smul_circleIntegral_sub_inv_smul hz).symm
      have hdist_pos : 0 < r - dist z c := sub_pos.mpr (Metric.mem_ball.mp hz)
      have hunif_inv : TendstoUniformlyOn (fun n w => (w - z)⁻¹ • f (φ n) w)
          (fun w => (w - z)⁻¹ • g w) atTop (Metric.sphere c r) := by
        rw [Metric.tendstoUniformlyOn_iff]
        intro ε hε
        have hu := Metric.tendstoUniformlyOn_iff.mp (hg_unif c hc r hr hsub) (ε * (r - dist z c)) (by positivity)
        refine hu.mono fun n hn w hw => ?_
        have hlb : r - dist z c ≤ ‖w - z‖ := by
          have hwc : ‖w - c‖ = r := by simpa [Metric.mem_sphere, dist_eq_norm] using hw
          have htri : ‖w - c‖ ≤ ‖w - z‖ + ‖z - c‖ := by
            simpa [sub_add_sub_cancel] using norm_add_le (w - z) (z - c)
          rw [dist_eq_norm] at hdist_pos ⊢; linarith
        rw [dist_eq_norm, ← smul_sub, norm_smul, norm_inv]
        have h1 : ‖g w - f (φ n) w‖ < ε * (r - dist z c) := by
          simpa [dist_eq_norm] using hn w (Metric.sphere_subset_closedBall hw)
        calc ‖w - z‖⁻¹ * ‖g w - f (φ n) w‖
            ≤ (r - dist z c)⁻¹ * ‖g w - f (φ n) w‖ :=
              mul_le_mul_of_nonneg_right (inv_anti₀ hdist_pos hlb) (norm_nonneg _)
          _ < (r - dist z c)⁻¹ * (ε * (r - dist z c)) :=
              mul_lt_mul_of_pos_left h1 (inv_pos.mpr hdist_pos)
          _ = ε := by field_simp [hdist_pos.ne']
      have hcont_inv : ∀ n, ContinuousOn (fun w => (w - z)⁻¹ • f (φ n) w) (Metric.sphere c r) := fun n => by
        have h1 : ContinuousOn (fun w : ℂ => (w - z)⁻¹) (Metric.sphere c r) :=
          (continuousOn_id.sub continuousOn_const).inv₀ fun w hw h0 => by
            change w - z = 0 at h0
            have heq : w = z := sub_eq_zero.mp h0
            subst heq
            linarith [Metric.mem_sphere.mp hw, Metric.mem_ball.mp hz]
        have h2 : ContinuousOn (f (φ n)) (Metric.sphere c r) :=
          ((hf_diff (φ n)).mono (Metric.sphere_subset_closedBall.trans hcb_r_U)).continuousOn
        exact h1.smul h2
      have ht_int := hunif_inv.tendsto_circleIntegral_of_continuousOn hr.le
        (Filter.Eventually.of_forall hcont_inv)
      have ht_rhs := ((continuous_const (y := (2 * Real.pi * Complex.I)⁻¹)).smul continuous_id).continuousAt.tendsto.comp ht_int
      have ht_lhs := hg_tend z (hcb_r_U (Metric.ball_subset_closedBall hz))
      have hfun_eq : (fun n => f (φ n) z) = fun n => (2 * Real.pi * Complex.I)⁻¹ • ∮ w in C(c, r), (w - z)⁻¹ • f (φ n) w :=
        funext hfn_eq
      rw [hfun_eq] at ht_lhs
      exact tendsto_nhds_unique ht_lhs ht_rhs
    have hg_diff : DifferentiableOn ℂ g U := by
      intro c hc
      obtain ⟨r₀, hr₀, hball⟩ := Metric.isOpen_iff.mp hU_open c hc
      set r : ℝ := r₀ / 4
      have hr : 0 < r := by positivity
      have hsub : Metric.closedBall c (2 * r) ⊆ U :=
        (Metric.closedBall_subset_ball (show 2 * r < r₀ by dsimp [r]; linarith)).trans hball
      have hcb_r_U : Metric.closedBall c r ⊆ U :=
        (Metric.closedBall_subset_closedBall (show r ≤ 2 * r by linarith)).trans hsub
      have hcont_g : ContinuousOn g (Metric.sphere c r) :=
        ((hg_unif c hc r hr hsub).continuousOn (Filter.Frequently.of_forall fun n =>
          ((hf_diff (φ n)).mono hcb_r_U).continuousOn)).mono Metric.sphere_subset_closedBall
      have hci : CircleIntegrable g c r := hcont_g.circleIntegrable hr.le
      have hc_not_sph : c ∉ Metric.sphere c |r| := by simp [abs_of_pos hr, hr.ne]
      have hder := (Complex.hasDerivAt_circleIntegral_sub_inv_smul hci hc_not_sph).const_smul
        (2 * Real.pi * Complex.I)⁻¹
      have hloc : g =ᶠ[𝓝 c] fun z => (2 * Real.pi * Complex.I)⁻¹ • ∮ w in C(c, r), (w - z)⁻¹ • g w :=
        Filter.eventually_of_mem (Metric.ball_mem_nhds c hr) (hcauchy_eq c hc r hr hsub)
      exact (hder.differentiableAt.congr_of_eventuallyEq hloc).differentiableWithinAt
    refine ⟨hg_diff, fun c hc r hr hsub => ?_⟩
    -- Cauchy derivative bound on `closedBall c (r / 2)`:
    -- `‖deriv (f (φ n)) z - deriv g z‖ = ‖deriv (f (φ n) - g) z‖ ≤ (2 / r) * sup_{w ∈ closedBall c r} ‖f (φ n) w - g w‖`!
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have hu := Metric.tendstoUniformlyOn_iff.mp (hg_unif c hc r hr hsub) (ε * (r / 4)) (by positivity)
    refine hu.mono fun n hn z hz => ?_
    have hsub_z : Metric.closedBall z (r / 2) ⊆ Metric.closedBall c r := fun w hw => by
      rw [Metric.mem_closedBall] at hz hw ⊢; linarith [dist_triangle w z c]
    have hsub_zU : Metric.closedBall z (r / 2) ⊆ U :=
      hsub_z.trans ((Metric.closedBall_subset_closedBall (by linarith)).trans hsub)
    have hdc : DiffContOnCl ℂ (fun w => g w - f (φ n) w) (Metric.ball z (r / 2)) :=
      ((hg_diff.sub (hf_diff (φ n))).mono hsub_zU).diffContOnCl_ball subset_rfl
    have hdg : DifferentiableAt ℂ g z :=
      hg_diff.differentiableAt (hU_open.mem_nhds (hsub_zU (Metric.mem_closedBall_self (half_pos hr).le)))
    have hdf : DifferentiableAt ℂ (f (φ n)) z :=
      (hf_diff (φ n)).differentiableAt (hU_open.mem_nhds (hsub_zU (Metric.mem_closedBall_self (half_pos hr).le)))
    have hsub_der : deriv (fun w => g w - f (φ n) w) z = deriv g z - deriv (f (φ n)) z :=
      deriv_sub hdg hdf
    rw [dist_eq_norm, ← hsub_der]
    have hbd_sph : ∀ w ∈ Metric.sphere z (r / 2), ‖g w - f (φ n) w‖ ≤ ε * (r / 4) := by
      intro w hw
      have h1 := hn w (hsub_z (Metric.sphere_subset_closedBall hw))
      rw [dist_eq_norm] at h1
      exact h1.le
    have hle := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (half_pos hr) hdc hbd_sph
    have hhalf : ε * (r / 4) / (r / 2) = ε / 2 := by field_simp [hr.ne']; ring
    linarith [half_lt_self hε]
  exact ⟨φ, g, hφ_mono, hg_diff_and_deriv.1, hg_bd, hg_unif, hg_diff_and_deriv.2⟩

/-- **Hurwitz's injectivity theorem:** If `f n → g` uniformly on compact balls in open connected `U`,
each `f n` is holomorphic and injective on `U`, and `deriv g x₀ ≠ 0` for some `x₀ ∈ U`, then
`g` is injective on `U`. -/
theorem hurwitz_injOn {U : Set ℂ} (hU_open : IsOpen U) (hU_conn : IsConnected U)
    {f : ℕ → ℂ → ℂ} {g : ℂ → ℂ}
    (hf_diff : ∀ n, DifferentiableOn ℂ (f n) U) (hf_inj : ∀ n, Set.InjOn (f n) U)
    (hg_diff : DifferentiableOn ℂ g U)
    (hunif : ∀ c ∈ U, ∀ r : ℝ, 0 < r → Metric.closedBall c (2 * r) ⊆ U →
      TendstoUniformlyOn f g atTop (Metric.closedBall c r))
    (hunif_d : ∀ c ∈ U, ∀ r : ℝ, 0 < r → Metric.closedBall c (2 * r) ⊆ U →
      TendstoUniformlyOn (fun n => deriv (f n)) (deriv g) atTop (Metric.closedBall c (r / 2)))
    {x₀ : ℂ} (hx₀ : x₀ ∈ U) (hd_ne : deriv g x₀ ≠ 0) :
    Set.InjOn g U := by
  intro z₁ hz₁ z₂ hz₂ hgz
  by_contra hne
  -- Let `G z := g z - g z₂`. Then `G z₁ = 0`, and `G` is NOT identically `0` near `z₁`!
  let G : ℂ → ℂ := fun z => g z - g z₂
  have hG_an : AnalyticOnNhd ℂ G U := fun z hz =>
    (hg_diff.analyticAt (hU_open.mem_nhds hz)).sub analyticAt_const
  have hG_not_ev0 : ¬ (∀ᶠ z in 𝓝 z₁, G z = 0) := by
    intro hev
    have hall : Set.EqOn G 0 U :=
      hG_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero hU_conn.isPreconnected hz₁ hev
    have hloc : g =ᶠ[𝓝 x₀] fun _ => g z₂ :=
      Filter.eventually_of_mem (hU_open.mem_nhds hx₀) fun z hz => sub_eq_zero.mp (hall hz)
    have h0 : deriv g x₀ = 0 := by rw [hloc.deriv_eq]; exact deriv_const x₀ (g z₂)
    exact hd_ne h0
  -- Factor `G z = (z - z₁)^k * q z` locally around `z₁` with `k ≥ 1` and `q` holomorphic and `q z₁ ≠ 0`!
  rcases hG_an z₁ hz₁ with ⟨p, hp⟩
  have hp_ne : p ≠ 0 := fun hp0 => hG_not_ev0 (hp.locally_zero_iff.mpr hp0)
  set k : ℕ := p.order
  let q : ℂ → ℂ := (Function.swap dslope z₁)^[k] G
  have hq_hp : HasFPowerSeriesAt q (FormalMultilinearSeries.fslope^[k] p) z₁ :=
    hp.has_fpower_series_iterate_dslope_fslope k
  have hq_an : AnalyticAt ℂ q z₁ := ⟨_, hq_hp⟩
  have hq_ne0 : q z₁ ≠ 0 := hp.iterate_dslope_fslope_ne_zero hp_ne
  have hG_fac : ∀ z : ℂ, G z = (z - z₁) ^ k * q z := fun z => by
    simpa [smul_eq_mul] using hp.eq_pow_order_mul_iterate_dslope z
  have hk_pos : 1 ≤ k := by
    by_contra hk0
    have hkeq : k = 0 := by omega
    have h0 : G z₁ = 0 := by simp [G, hgz]
    rw [hG_fac z₁, hkeq, pow_zero, one_mul] at h0
    exact hq_ne0 h0
  -- Choose `r > 0` small enough that `closedBall z₁ (4*r) ⊆ U`, `z₂ ∉ closedBall z₁ r`,
  -- and `q` is holomorphic and nonvanishing on `ball z₁ (2*r)`!
  obtain ⟨r₁, hr₁, hball₁⟩ := Metric.isOpen_iff.mp hU_open z₁ hz₁
  have hq_diff_ev : ∀ᶠ z in 𝓝 z₁, DifferentiableAt ℂ q z :=
    hq_an.eventually_analyticAt.mono fun _ h => h.differentiableAt
  have hq_ne_ev : ∀ᶠ z in 𝓝 z₁, q z ≠ 0 := hq_an.continuousAt.eventually_ne hq_ne0
  obtain ⟨r₂, hr₂, hball₂⟩ := Metric.eventually_nhds_iff.mp (hq_diff_ev.and hq_ne_ev)
  set r : ℝ := min (min (r₁ / 5) (r₂ / 2)) (dist z₁ z₂ / 2)
  have hr : 0 < r := lt_min (lt_min (by positivity) (half_pos hr₂)) (half_pos (dist_pos.mpr hne))
  have hcb4_U : Metric.closedBall z₁ (4 * r) ⊆ U := fun z hz => by
    apply hball₁
    rw [Metric.mem_closedBall] at hz
    have h1 : r ≤ r₁ / 5 := (min_le_left _ _).trans (min_le_left _ _)
    exact Metric.mem_ball.mpr (by linarith)
  have hcb_q : ∀ z ∈ Metric.closedBall z₁ r, DifferentiableAt ℂ q z ∧ q z ≠ 0 := fun z hz => by
    apply hball₂
    rw [Metric.mem_closedBall] at hz
    have h1 : r ≤ r₂ / 2 := (min_le_left _ _).trans (min_le_right _ _)
    linarith
  have hz₂_out : z₂ ∉ Metric.closedBall z₁ r := by
    intro hm
    rw [Metric.mem_closedBall, dist_comm] at hm
    have h1 : r ≤ dist z₁ z₂ / 2 := min_le_right _ _
    linarith [dist_pos.mpr hne]
  -- 1. Compute `∮ w in C(z₁, r), deriv G w / G w = 2 * π * I * k ≠ 0`
  have hG_ne_sph : ∀ w ∈ Metric.sphere z₁ r, G w ≠ 0 := fun w hw => by
    rw [hG_fac w]
    have hne_w : w - z₁ ≠ 0 := sub_ne_zero.mpr fun heq => by
      have := Metric.mem_sphere.mp hw; rw [heq, dist_self] at this; linarith
    exact mul_ne_zero (pow_ne_zero k hne_w) (hcb_q w (Metric.sphere_subset_closedBall hw)).2
  have hquot_eq : ∀ w ∈ Metric.sphere z₁ r,
      deriv G w / G w = (k : ℂ) * (w - z₁)⁻¹ + deriv q w / q w := by
    intro w hw
    have hqw := hcb_q w (Metric.sphere_subset_closedBall hw)
    have hne_w : w - z₁ ≠ 0 := sub_ne_zero.mpr fun heq => by
      have := Metric.mem_sphere.mp hw; rw [heq, dist_self] at this; linarith
    have hd1 : HasDerivAt (fun z => (z - z₁) ^ k) ((k : ℂ) * (w - z₁) ^ (k - 1)) w := by
      simpa [Pi.pow_def] using ((hasDerivAt_id w).sub_const z₁).pow k
    have hdG : HasDerivAt G (((k : ℂ) * (w - z₁) ^ (k - 1)) * q w + (w - z₁) ^ k * deriv q w) w := by
      have heq_f : G = fun z => (z - z₁) ^ k * q z := funext hG_fac
      rw [heq_f]; exact hd1.mul hqw.1.hasDerivAt
    rw [hdG.deriv, hG_fac w]
    have hpow_ne : (w - z₁) ^ k ≠ 0 := pow_ne_zero k hne_w
    have hpow_split : (w - z₁) ^ k = (w - z₁) * (w - z₁) ^ (k - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hk_pos, pow_succ']
    field_simp [hpow_ne, hqw.2, hne_w]
    rw [hpow_split]; ring
  have hq_int0 : (∮ w in C(z₁, r), deriv q w / q w) = 0 := by
    have hq_open : DifferentiableOn ℂ q (Metric.ball z₁ (3 * r / 2)) := fun z hz => by
      have hz_r2 : dist z z₁ < r₂ := by
        have := Metric.mem_ball.mp hz
        have h1 : r ≤ r₂ / 2 := (min_le_left _ _).trans (min_le_right _ _)
        linarith
      exact (hball₂ hz_r2).1.differentiableWithinAt
    have hq_quot_diff : DifferentiableOn ℂ (fun z => deriv q z / q z) (Metric.ball z₁ (3 * r / 2)) :=
      (hq_open.deriv Metric.isOpen_ball).div hq_open fun z hz => by
        have hz_r2 : dist z z₁ < r₂ := by
          have := Metric.mem_ball.mp hz
          have h1 : r ≤ r₂ / 2 := (min_le_left _ _).trans (min_le_right _ _)
          linarith
        exact (hball₂ hz_r2).2
    have hcb_in : Metric.closedBall z₁ r ⊆ Metric.ball z₁ (3 * r / 2) :=
      Metric.closedBall_subset_ball (by linarith)
    exact Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable hr.le Set.countable_empty
      (hq_quot_diff.continuousOn.mono hcb_in) fun z hz =>
        hq_quot_diff.differentiableAt (Metric.isOpen_ball.mem_nhds (hcb_in (Metric.ball_subset_closedBall hz.1)))
  have hG_int_val : (∮ w in C(z₁, r), deriv G w / G w) = (k : ℂ) * (2 * Real.pi * Complex.I) := by
    rw [circleIntegral.integral_congr hr.le hquot_eq]
    have hci1 : CircleIntegrable (fun w => (k : ℂ) * (w - z₁)⁻¹) z₁ r := by
      refine (ContinuousOn.mul continuousOn_const
        ((continuousOn_id.sub continuousOn_const).inv₀ fun w hw h0 => by
          change w - z₁ = 0 at h0
          have := Metric.mem_sphere.mp hw; rw [sub_eq_zero.mp h0, dist_self] at this; linarith)).circleIntegrable hr.le
    have hci2 : CircleIntegrable (fun w => deriv q w / q w) z₁ r := by
      have hq_open : DifferentiableOn ℂ q (Metric.ball z₁ (3 * r / 2)) := fun z hz =>
        (hball₂ (by have := Metric.mem_ball.mp hz; have : r ≤ r₂ / 2 := (min_le_left _ _).trans (min_le_right _ _); linarith)).1.differentiableWithinAt
      have hq_quot := (hq_open.deriv Metric.isOpen_ball).div hq_open fun z hz =>
        (hball₂ (by have := Metric.mem_ball.mp hz; have : r ≤ r₂ / 2 := (min_le_left _ _).trans (min_le_right _ _); linarith)).2
      exact (hq_quot.continuousOn.mono (Metric.sphere_subset_closedBall.trans (Metric.closedBall_subset_ball (by linarith)))).circleIntegrable hr.le
    rw [circleIntegral.integral_add hci1 hci2, hq_int0, add_zero]
    have hsmul : (fun w => (k : ℂ) * (w - z₁)⁻¹) = fun w => (k : ℂ) • (w - z₁)⁻¹ := by ext w; simp [smul_eq_mul]
    rw [hsmul, circleIntegral.integral_smul, circleIntegral.integral_sub_inv_of_mem_ball (Metric.mem_ball_self hr), smul_eq_mul]
  -- 2. On the other hand, for every `n`, `H_n w := f n w - f n z₂` is nonvanishing on `closedBall z₁ r`
  --    (by injectivity of `f n`!), so `∮ deriv H_n / H_n = 0`, and `deriv H_n / H_n → deriv G / G` uniformly on `sphere z₁ r`!
  let H : ℕ → ℂ → ℂ := fun n w => f n w - f n z₂
  have hH_int0 : ∀ n, (∮ w in C(z₁, r), deriv (H n) w / H n w) = 0 := fun n => by
    have hH_diff : DifferentiableOn ℂ (H n) (Metric.ball z₁ (3 * r / 2)) :=
      ((hf_diff n).mono ((Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by linarith))).trans hcb4_U)).sub
        (differentiableOn_const _)
    have hH_ne : ∀ w ∈ Metric.closedBall z₁ r, H n w ≠ 0 := fun w hw h0 => by
      have hwU : w ∈ U := hcb4_U (Metric.closedBall_subset_closedBall (by linarith) hw)
      have heq : w = z₂ := hf_inj n hwU hz₂ (sub_eq_zero.mp h0)
      exact hz₂_out (heq ▸ hw)
    have hH_quot_diff : DifferentiableOn ℂ (fun w => deriv (H n) w / H n w) (Metric.ball z₁ r) :=
      ((hH_diff.mono (Metric.ball_subset_ball (by linarith))).deriv Metric.isOpen_ball).div
        (hH_diff.mono (Metric.ball_subset_ball (by linarith)))
        (fun w hw => hH_ne w (Metric.ball_subset_closedBall hw))
    have hH_quot_cont : ContinuousOn (fun w => deriv (H n) w / H n w) (Metric.closedBall z₁ r) :=
      ((hH_diff.deriv Metric.isOpen_ball).continuousOn.mono (Metric.closedBall_subset_ball (by linarith))).div
        (hH_diff.continuousOn.mono (Metric.closedBall_subset_ball (by linarith))) hH_ne
    exact Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable hr.le Set.countable_empty
      hH_quot_cont fun w hw => hH_quot_diff.differentiableAt (Metric.isOpen_ball.mem_nhds hw.1)
  -- Uniform convergence of `H n → G` and `deriv (H n) → deriv G` on `sphere z₁ r`!
  have hunif_r : TendstoUniformlyOn f g atTop (Metric.closedBall z₁ (2 * r)) :=
    hunif z₁ hz₁ (2 * r) (by positivity) (by convert hcb4_U using 2; ring)
  have hunif_dr : TendstoUniformlyOn (fun n => deriv (f n)) (deriv g) atTop (Metric.closedBall z₁ r) := by
    have h := hunif_d z₁ hz₁ (2 * r) (by positivity) (by convert hcb4_U using 2; ring)
    simpa [show 2 * r / 2 = r by ring] using h
  have ht_z₂ : Tendsto (fun n => f n z₂) atTop (𝓝 (g z₂)) := by
    obtain ⟨ρ, hρ, hbρ⟩ := Metric.isOpen_iff.mp hU_open z₂ hz₂
    have hsubρ : Metric.closedBall z₂ (2 * (ρ / 4)) ⊆ U :=
      (Metric.closedBall_subset_ball (by linarith)).trans hbρ
    exact (hunif z₂ hz₂ (ρ / 4) (by positivity) hsubρ).tendsto_at (Metric.mem_closedBall_self (by positivity))
  have hunif_H : TendstoUniformlyOn H G atTop (Metric.sphere z₁ r) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have h1 := Metric.tendstoUniformlyOn_iff.mp hunif_r (ε / 2) (half_pos hε)
    have h2 := Metric.tendsto_atTop.mp ht_z₂ (ε / 2) (half_pos hε)
    rw [Filter.eventually_atTop] at h1 ⊢
    rcases h1 with ⟨N₁, hN₁⟩; rcases h2 with ⟨N₂, hN₂⟩
    refine ⟨max N₁ N₂, fun n hn w hw => ?_⟩
    have hw2 : w ∈ Metric.closedBall z₁ (2 * r) :=
      Metric.sphere_subset_closedBall hw |> Metric.closedBall_subset_closedBall (by linarith)
    have ha := hN₁ n ((le_max_left N₁ N₂).trans hn) w hw2
    have hb := hN₂ n ((le_max_right N₁ N₂).trans hn)
    rw [dist_eq_norm] at ha hb ⊢
    have heq : G w - H n w = (g w - f n w) - (g z₂ - f n z₂) := by dsimp [G, H]; ring
    rw [heq]
    calc ‖(g w - f n w) - (g z₂ - f n z₂)‖ ≤ ‖g w - f n w‖ + ‖g z₂ - f n z₂‖ := norm_sub_le _ _
      _ < ε / 2 + ε / 2 := add_lt_add ha (by rw [norm_sub_rev]; exact hb)
      _ = ε := by ring
  have hunif_dH : TendstoUniformlyOn (fun n => deriv (H n)) (deriv G) atTop (Metric.sphere z₁ r) := by
    have hdeq_G : deriv G = deriv g := by ext w; exact deriv_sub_const (g z₂)
    have hdeq_H : ∀ n, deriv (H n) = deriv (f n) := fun n => by ext w; exact deriv_sub_const (f n z₂)
    simp only [hdeq_G, hdeq_H]
    exact hunif_dr.mono Metric.sphere_subset_closedBall
  -- Positive lower bound `m > 0` for `‖G‖` and upper bound `M_d` for `‖deriv G‖` on compact `sphere z₁ r`
  have hsph_ne : (Metric.sphere z₁ r).Nonempty :=
    ⟨z₁ + (r : ℂ), by simp [abs_of_pos hr]⟩
  have hG_cont_sph : ContinuousOn G (Metric.sphere z₁ r) :=
    ((hg_diff.continuousOn.mono ((Metric.sphere_subset_closedBall.trans
      (Metric.closedBall_subset_closedBall (by linarith))).trans hcb4_U)).sub continuousOn_const)
  obtain ⟨w_min, hw_min, hmin⟩ := (isCompact_sphere z₁ r).exists_isMinOn hsph_ne hG_cont_sph.norm
  set m : ℝ := ‖G w_min‖
  have hm_pos : 0 < m := norm_pos_iff.mpr (hG_ne_sph w_min hw_min)
  have hdG_cont_sph : ContinuousOn (deriv G) (Metric.sphere z₁ r) := by
    have hdeq_G : deriv G = deriv g := by ext w; exact deriv_sub_const (g z₂)
    rw [hdeq_G]
    exact ((hg_diff.deriv hU_open).continuousOn.mono
      ((Metric.sphere_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by linarith))).trans hcb4_U))
  obtain ⟨M₀, hM₀⟩ := (isCompact_sphere z₁ r).exists_bound_of_continuousOn hdG_cont_sph
  set M_d : ℝ := max M₀ 1
  have hMd_pos : 0 < M_d := by positivity
  -- Uniform convergence of `deriv (H n) / H n → deriv G / G` on `sphere z₁ r`
  have hunif_quot : TendstoUniformlyOn (fun n w => deriv (H n) w / H n w)
      (fun w => deriv G w / G w) atTop (Metric.sphere z₁ r) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    set η₁ : ℝ := min (m / 2) (ε * m ^ 2 / (4 * M_d))
    set η₂ : ℝ := ε * m / 4
    have h1 := Metric.tendstoUniformlyOn_iff.mp hunif_H η₁ (lt_min (half_pos hm_pos) (by positivity))
    have h2 := Metric.tendstoUniformlyOn_iff.mp hunif_dH η₂ (by positivity)
    refine (h1.and h2).mono fun n ⟨hnH, hndH⟩ w hw => ?_
    have hm_w : m ≤ ‖G w‖ := hmin hw
    have hH_close : ‖G w - H n w‖ < η₁ := by simpa [dist_eq_norm] using hnH w hw
    have hdH_close : ‖deriv G w - deriv (H n) w‖ < η₂ := by simpa [dist_eq_norm] using hndH w hw
    have hH_lb : m / 2 ≤ ‖H n w‖ := by
      have htri : ‖G w‖ ≤ ‖G w - H n w‖ + ‖H n w‖ := by
        simpa [sub_add_cancel] using norm_add_le (G w - H n w) (H n w)
      linarith [hH_close.trans_le (min_le_left _ _)]
    have hGw_ne : G w ≠ 0 := hG_ne_sph w hw
    have hHw_ne : H n w ≠ 0 := fun h0 => by rw [h0, norm_zero] at hH_lb; linarith
    have halg : deriv G w / G w - deriv (H n) w / H n w =
        (deriv G w - deriv (H n) w) / H n w + deriv G w * (H n w - G w) / (G w * H n w) := by
      field_simp [hGw_ne, hHw_ne]; ring
    rw [dist_eq_norm, halg]
    have ht1 : ‖(deriv G w - deriv (H n) w) / H n w‖ < ε / 2 := by
      rw [norm_div]
      calc ‖deriv G w - deriv (H n) w‖ / ‖H n w‖
          ≤ ‖deriv G w - deriv (H n) w‖ / (m / 2) :=
            div_le_div_of_nonneg_left (norm_nonneg _) (half_pos hm_pos) hH_lb
        _ < η₂ / (m / 2) := div_lt_div_of_pos_right hdH_close (half_pos hm_pos)
        _ = ε / 2 := by dsimp [η₂]; field_simp [hm_pos.ne']; ring
    have ht2 : ‖deriv G w * (H n w - G w) / (G w * H n w)‖ < ε / 2 := by
      rw [norm_div, norm_mul, norm_mul, norm_sub_rev]
      have hnum : ‖deriv G w‖ * ‖G w - H n w‖ < M_d * (ε * m ^ 2 / (4 * M_d)) := by
        have h1' : ‖deriv G w‖ ≤ M_d := (hM₀ w hw).trans (le_max_left _ _)
        have h2' : ‖G w - H n w‖ < ε * m ^ 2 / (4 * M_d) := hH_close.trans_le (min_le_right _ _)
        calc ‖deriv G w‖ * ‖G w - H n w‖ ≤ M_d * ‖G w - H n w‖ :=
              mul_le_mul_of_nonneg_right h1' (norm_nonneg _)
          _ < M_d * (ε * m ^ 2 / (4 * M_d)) := mul_lt_mul_of_pos_left h2' hMd_pos
      have hden : m ^ 2 / 2 ≤ ‖G w‖ * ‖H n w‖ := by nlinarith
      calc ‖deriv G w‖ * ‖G w - H n w‖ / (‖G w‖ * ‖H n w‖)
          ≤ ‖deriv G w‖ * ‖G w - H n w‖ / (m ^ 2 / 2) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hden
        _ < (M_d * (ε * m ^ 2 / (4 * M_d))) / (m ^ 2 / 2) :=
            div_lt_div_of_pos_right hnum (by positivity)
        _ = ε / 2 := by field_simp [hMd_pos.ne', hm_pos.ne']; ring
    calc ‖(deriv G w - deriv (H n) w) / H n w + deriv G w * (H n w - G w) / (G w * H n w)‖
        ≤ ‖(deriv G w - deriv (H n) w) / H n w‖ + ‖deriv G w * (H n w - G w) / (G w * H n w)‖ := norm_add_le _ _
      _ < ε / 2 + ε / 2 := add_lt_add ht1 ht2
      _ = ε := by ring
  have hcont_Hn : ∀ n, ContinuousOn (fun w => deriv (H n) w / H n w) (Metric.sphere z₁ r) := fun n => by
    have hdeq : deriv (H n) = deriv (f n) := by ext w; exact deriv_sub_const (f n z₂)
    rw [hdeq]
    refine (((hf_diff n).deriv hU_open).continuousOn.mono
      ((Metric.sphere_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by linarith))).trans hcb4_U)).div
      (((hf_diff n).continuousOn.mono
        ((Metric.sphere_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by linarith))).trans hcb4_U)).sub
        continuousOn_const) fun w hw h0 => by
        have hwU : w ∈ U := hcb4_U (Metric.closedBall_subset_closedBall (by linarith) (Metric.sphere_subset_closedBall hw))
        have heq : w = z₂ := hf_inj n hwU hz₂ (sub_eq_zero.mp h0)
        exact hz₂_out (heq ▸ Metric.sphere_subset_closedBall hw)
  have ht_int := hunif_quot.tendsto_circleIntegral_of_continuousOn hr.le (Filter.Eventually.of_forall hcont_Hn)
  have ht0 : Tendsto (fun n => ∮ w in C(z₁, r), deriv (H n) w / H n w) atTop (𝓝 0) := by
    simp only [hH_int0]; exact tendsto_const_nhds
  have hzero_eq : (∮ w in C(z₁, r), deriv G w / G w) = 0 := tendsto_nhds_unique ht_int ht0
  rw [hG_int_val] at hzero_eq
  have hk_ne : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h2pi_ne : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
  exact mul_ne_zero hk_ne h2pi_ne hzero_eq

/-! ### 4. Riemann Mapping Theorem (Rudin's maximization) -/

/-- **Riemann Mapping Theorem:** Every proper open connected domain `U ⊂neq ℂ` whose complement has
only unbounded components admits a biholomorphism `φ : ball 0 1 → U` with `φ 0 = x₀` (and
holomorphic inverse `ψ : U → ball 0 1`). -/
theorem riemann_mapping_theorem {U : Set ℂ} (hU_open : IsOpen U) (hU_conn : IsConnected U)
    (hU_ne : U ≠ Set.univ) (hunb : ∀ w ∈ Uᶜ, ¬ Bornology.IsBounded (connectedComponentIn Uᶜ w))
    {x₀ : ℂ} (hx₀ : x₀ ∈ U) :
    ∃ (φ ψ : ℂ → ℂ),
      DifferentiableOn ℂ φ (Metric.ball 0 1) ∧
      DifferentiableOn ℂ ψ U ∧
      Set.BijOn φ (Metric.ball 0 1) U ∧
      Set.BijOn ψ U (Metric.ball 0 1) ∧
      (∀ w ∈ Metric.ball (0 : ℂ) 1, ψ (φ w) = w) ∧
      (∀ z ∈ U, φ (ψ z) = z) ∧
      φ 0 = x₀ := by
  let Fset : Set (ℂ → ℂ) :=
    {f : ℂ → ℂ | DifferentiableOn ℂ f U ∧ Set.InjOn f U ∧
      (∀ z ∈ U, f z ∈ Metric.ball (0 : ℂ) 1) ∧ f x₀ = 0}
  obtain ⟨h₀, hh₀_diff, hh₀_inj, hh₀_ball, hh₀_x₀, hh₀_dne⟩ :=
    exists_holo_inj_into_disk hU_open hU_conn hU_ne hunb hx₀
  have hh₀_mem : h₀ ∈ Fset := ⟨hh₀_diff, hh₀_inj, hh₀_ball, hh₀_x₀⟩
  let Sval : Set ℝ := (fun f => ‖deriv f x₀‖) '' Fset
  have hS_ne : Sval.Nonempty := ⟨‖deriv h₀ x₀‖, h₀, hh₀_mem, rfl⟩
  -- `Sval` is bounded above by `1 / r₀` (Cauchy estimate at `x₀`)
  obtain ⟨r₀, hr₀, hball₀⟩ := Metric.isOpen_iff.mp hU_open x₀ hx₀
  have hS_bdd : BddAbove Sval := by
    refine ⟨1 / (r₀ / 2), ?_⟩
    rintro _ ⟨f, ⟨hf_diff, _, hf_ball, _⟩, rfl⟩
    have hdc : DiffContOnCl ℂ f (Metric.ball x₀ (r₀ / 2)) :=
      (hf_diff.mono ((Metric.closedBall_subset_ball (half_lt_self hr₀)).trans hball₀)).diffContOnCl_ball subset_rfl
    exact Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (half_pos hr₀) hdc fun z hz => by
      have hzU : z ∈ U := hball₀ (Metric.closedBall_subset_ball (half_lt_self hr₀) (Metric.sphere_subset_closedBall hz))
      exact (Metric.mem_ball.mp (hf_ball z hzU)).le |> fun h => by simpa [dist_zero_right] using h
  set M : ℝ := sSup Sval
  have hM_pos : 0 < M := lt_of_lt_of_le (norm_pos_iff.mpr hh₀_dne) (le_csSup hS_bdd ⟨h₀, hh₀_mem, rfl⟩)
  -- Pick a maximizing sequence `f_seq n ∈ Fset` with `‖deriv (f_seq n) x₀‖ > M - 1 / (n + 1)`
  have hex_seq : ∀ n : ℕ, ∃ f ∈ Fset, M - 1 / ((n : ℝ) + 1) < ‖deriv f x₀‖ := by
    intro n
    have hlt : M - 1 / ((n : ℝ) + 1) < sSup Sval := by
      have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
    rcases exists_lt_of_lt_csSup hS_ne hlt with ⟨y, ⟨f, hf, rfl⟩, hy⟩
    exact ⟨f, hf, hy⟩
  choose f_seq hf_seq_mem hf_seq_gt using hex_seq
  -- Extract a Montel subsequence converging to `ψ`
  obtain ⟨φ_sub, ψ, hφ_mono, hψ_diff, hψ_bd, hunif, hunif_d⟩ := montel_extract hU_open f_seq
    (fun n => (hf_seq_mem n).1)
    (fun n z hz => by
      have := Metric.mem_ball.mp ((hf_seq_mem n).2.2.1 z hz)
      simpa [dist_zero_right] using this.le)
  have hψ_x₀ : ψ x₀ = 0 := by
    have hsub₀ : Metric.closedBall x₀ (2 * (r₀ / 4)) ⊆ U :=
      (Metric.closedBall_subset_ball (by linarith)).trans hball₀
    have ht := (hunif x₀ hx₀ (r₀ / 4) (by positivity) hsub₀).tendsto_at (Metric.mem_closedBall_self (by positivity))
    have h0 : ∀ n, f_seq (φ_sub n) x₀ = 0 := fun n => (hf_seq_mem (φ_sub n)).2.2.2
    simp only [h0] at ht
    exact tendsto_nhds_unique ht tendsto_const_nhds
  have hψ_d_eq : ‖deriv ψ x₀‖ = M := by
    have hsub₀ : Metric.closedBall x₀ (2 * (r₀ / 4)) ⊆ U :=
      (Metric.closedBall_subset_ball (by linarith)).trans hball₀
    have ht := continuous_norm.continuousAt.tendsto.comp
      ((hunif_d x₀ hx₀ (r₀ / 4) (by positivity) hsub₀).tendsto_at (Metric.mem_closedBall_self (by positivity)))
    refine le_antisymm ?_ ?_
    · exact le_of_tendsto ht (Filter.Eventually.of_forall fun n =>
        le_csSup hS_bdd ⟨f_seq (φ_sub n), hf_seq_mem (φ_sub n), rfl⟩)
    · have hlow : Tendsto (fun n : ℕ => M - 1 / ((φ_sub n : ℝ) + 1)) atTop (𝓝 M) := by
        have ht0 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
          tendsto_one_div_add_atTop_nhds_zero_nat
        have ht0' := ht0.comp hφ_mono.tendsto_atTop
        simpa using tendsto_const_nhds.sub ht0'
      exact le_of_tendsto_of_tendsto hlow ht (Filter.Eventually.of_forall fun n => (hf_seq_gt (φ_sub n)).le)
  have hψ_dne : deriv ψ x₀ ≠ 0 := fun h0 => by rw [h0, norm_zero] at hψ_d_eq; linarith
  -- By Hurwitz, `ψ` is injective on `U`!
  have hψ_inj : Set.InjOn ψ U := hurwitz_injOn hU_open hU_conn
    (fun n => (hf_seq_mem (φ_sub n)).1) (fun n => (hf_seq_mem (φ_sub n)).2.1)
    hψ_diff hunif hunif_d hx₀ hψ_dne
  -- By Open Mapping (`holo_isOpen_image`), `ψ '' U ⊆ ball 0 1` (cannot attain norm `1`)!
  have hψ_ball : ∀ z ∈ U, ψ z ∈ Metric.ball (0 : ℂ) 1 := by
    intro z hz
    rw [Metric.mem_ball, dist_zero_right]
    refine lt_of_le_of_ne (hψ_bd z hz) fun heq => ?_
    have himg_open : IsOpen (ψ '' U) := holo_isOpen_image hU_open hU_open subset_rfl hψ_diff hψ_inj
    obtain ⟨δ, hδ, hbδ⟩ := Metric.isOpen_iff.mp himg_open (ψ z) ⟨z, hz, rfl⟩
    set w : ℂ := ((1 + δ / 2 : ℝ) : ℂ) * ψ z
    have hw_in : w ∈ Metric.ball (ψ z) δ := by
      rw [Metric.mem_ball, dist_eq_norm]
      have hrew : w - ψ z = ((δ / 2 : ℝ) : ℂ) * ψ z := by dsimp [w]; push_cast; ring
      rw [hrew, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hδ), heq, mul_one]
      exact half_lt_self hδ
    rcases hbδ hw_in with ⟨z', hz'U, hψz'⟩
    have hnorm_w : ‖w‖ = 1 + δ / 2 := by
      dsimp [w]; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith), heq, mul_one]
    linarith [hψ_bd z' hz'U, hψz'.symm ▸ hnorm_w]
  -- Surjectivity: `ψ '' U = ball 0 1` by Rudin's square-root trick!
  have hψ_surj : Set.SurjOn ψ U (Metric.ball (0 : ℂ) 1) := by
    intro α hα
    by_contra hnot
    have hα_norm : ‖α‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hα
    have hneg_α : ‖-α‖ < 1 := by rwa [norm_neg]
    have hα_ne0 : α ≠ 0 := fun h0 => hnot ⟨x₀, hx₀, hψ_x₀.trans h0.symm⟩
    have hα_pos : 0 < ‖α‖ := norm_pos_iff.mpr hα_ne0
    let φ₁ : ℂ → ℂ := fun z => diskMobius (-α) (ψ z)
    have hφ₁_diff : DifferentiableOn ℂ φ₁ U := fun z hz =>
      (diskMobius_hasDerivAt hneg_α (by simpa [Metric.mem_ball, dist_zero_right] using hψ_ball z hz)).differentiableAt.comp_differentiableWithinAt z (hψ_diff z hz)
    have hφ₁_ne : ∀ z ∈ U, φ₁ z ≠ 0 := fun z hz h0 => by
      dsimp only [φ₁, diskMobius] at h0
      have hden := diskMobius_denom_ne_zero hneg_α (by simpa [Metric.mem_ball, dist_zero_right] using hψ_ball z hz)
      have hnum : ψ z + -α = 0 := (div_eq_zero_iff.mp h0).resolve_right hden
      exact hnot ⟨z, hz, by linear_combination hnum⟩
    have hφ₁_ball : ∀ z ∈ U, ‖φ₁ z‖ < 1 := fun z hz => by
      simpa [Metric.mem_ball, dist_zero_right] using
        diskMobius_mem_ball hneg_α (by simpa [Metric.mem_ball, dist_zero_right] using hψ_ball z hz)
    obtain ⟨s, hs_diff, hs_sq⟩ := exists_holo_sqrt hU_open hU_conn hunb hφ₁_diff hφ₁_ne
    have hs_inj : Set.InjOn s U := fun z₁ hz₁ z₂ hz₂ heq => by
      have h1 : φ₁ z₁ = φ₁ z₂ := by rw [← hs_sq z₁ hz₁, ← hs_sq z₂ hz₂, heq]
      have h2 := (diskMobius_bijOn hneg_α).injOn (hψ_ball z₁ hz₁) (hψ_ball z₂ hz₂) h1
      exact hψ_inj hz₁ hz₂ h2
    have hs_ball : ∀ z ∈ U, ‖s z‖ < 1 := fun z hz => by
      have hsq : ‖s z‖ ^ 2 < 1 := by rw [← norm_pow, hs_sq z hz]; exact hφ₁_ball z hz
      nlinarith [norm_nonneg (s z)]
    set β : ℂ := s x₀
    have hβ_sq : ‖β‖ ^ 2 = ‖α‖ := by
      have h1 : β ^ 2 = -α := by
        rw [hs_sq x₀ hx₀]; simp [φ₁, diskMobius, hψ_x₀]
      rw [← norm_pow, h1, norm_neg]
    have hβ_lt1 : ‖β‖ < 1 := hs_ball x₀ hx₀
    have hβ_pos : 0 < ‖β‖ := by nlinarith [norm_nonneg β]
    have hneg_β : ‖-β‖ < 1 := by rwa [norm_neg]
    let g : ℂ → ℂ := fun z => diskMobius (-β) (s z)
    have hg_mem : g ∈ Fset := by
      refine ⟨fun z hz => (diskMobius_hasDerivAt hneg_β (hs_ball z hz)).differentiableAt.comp_differentiableWithinAt z (hs_diff z hz),
        fun z₁ hz₁ z₂ hz₂ heq => hs_inj hz₁ hz₂ ((diskMobius_bijOn hneg_β).injOn
          (Metric.mem_ball.mpr (by simpa [dist_zero_right] using hs_ball z₁ hz₁))
          (Metric.mem_ball.mpr (by simpa [dist_zero_right] using hs_ball z₂ hz₂)) heq),
        fun z hz => diskMobius_mem_ball hneg_β (hs_ball z hz),
        by simp [g, diskMobius, β]⟩
    -- Compute `‖deriv g x₀‖ = (1 + ‖α‖) / (2 * ‖β‖) * M > M`!
    have hd_φ₁ : HasDerivAt φ₁ (((1 - ‖α‖ ^ 2 : ℝ) : ℂ) * deriv ψ x₀) x₀ := by
      have h1 := diskMobius_hasDerivAt hneg_α (show ‖ψ x₀‖ < 1 by rw [hψ_x₀, norm_zero]; exact zero_lt_one)
      have h2 := (hψ_diff.differentiableAt (hU_open.mem_nhds hx₀)).hasDerivAt
      have hcomp := h1.comp x₀ h2
      simpa [φ₁, Function.comp_def, hψ_x₀, norm_neg] using hcomp
    have hd_sq : HasDerivAt (fun z => s z ^ 2) (2 * β * deriv s x₀) x₀ := by
      have h1 := (hs_diff.differentiableAt (hU_open.mem_nhds hx₀)).hasDerivAt
      simpa [Pi.pow_def, β, mul_comm, mul_assoc] using h1.pow 2
    have hloc_sq : (fun z => s z ^ 2) =ᶠ[𝓝 x₀] φ₁ :=
      Filter.eventually_of_mem (hU_open.mem_nhds hx₀) hs_sq
    have hder_s_eq : 2 * β * deriv s x₀ = ((1 - ‖α‖ ^ 2 : ℝ) : ℂ) * deriv ψ x₀ := by
      rw [← hd_sq.deriv, hloc_sq.deriv_eq, hd_φ₁.deriv]
    have hd_g : HasDerivAt g ((((1 - ‖β‖ ^ 2 : ℝ) : ℂ) / (1 + starRingEnd ℂ (-β) * β) ^ 2) * deriv s x₀) x₀ := by
      have h1 := diskMobius_hasDerivAt hneg_β hβ_lt1
      have h2 := (hs_diff.differentiableAt (hU_open.mem_nhds hx₀)).hasDerivAt
      simpa [g, Function.comp_def, norm_neg] using h1.comp x₀ h2
    have hden_β : 1 + starRingEnd ℂ (-β) * β = ((1 - ‖β‖ ^ 2 : ℝ) : ℂ) := by
      rw [map_neg, neg_mul, mul_comm (starRingEnd ℂ β) β, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      push_cast; ring
    have h1mβ : 0 < 1 - ‖β‖ ^ 2 := by nlinarith [norm_nonneg β]
    have h1mβ_ne : ((1 - ‖β‖ ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h1mβ.ne'
    have hnorm_s : 2 * ‖β‖ * ‖deriv s x₀‖ = (1 - ‖α‖ ^ 2) * M := by
      have h := congrArg norm hder_s_eq
      simp only [norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs, hψ_d_eq] at h
      rwa [abs_of_pos (by nlinarith : 0 < 1 - ‖α‖ ^ 2)] at h
    have hnorm_g : ‖deriv g x₀‖ = (1 / (1 - ‖β‖ ^ 2)) * ‖deriv s x₀‖ := by
      rw [hd_g.deriv, hden_β]
      have hsimp : ((1 - ‖β‖ ^ 2 : ℝ) : ℂ) / ((1 - ‖β‖ ^ 2 : ℝ) : ℂ) ^ 2 = (((1 - ‖β‖ ^ 2 : ℝ) : ℂ))⁻¹ := by
        field_simp [h1mβ_ne]
      rw [hsimp, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h1mβ, one_div]
    have hgt_M : M < ‖deriv g x₀‖ := by
      have h1 : 2 * ‖β‖ * (1 - ‖β‖ ^ 2) * ‖deriv g x₀‖ = (1 - ‖α‖ ^ 2) * M := by
        rw [hnorm_g]
        have : 2 * ‖β‖ * (1 - ‖β‖ ^ 2) * (1 / (1 - ‖β‖ ^ 2) * ‖deriv s x₀‖) = 2 * ‖β‖ * ‖deriv s x₀‖ := by
          field_simp [h1mβ.ne']
        rw [this, hnorm_s]
      have hfac : 1 - ‖α‖ ^ 2 = (1 - ‖β‖ ^ 2) * (1 + ‖β‖ ^ 2) := by rw [← hβ_sq]; ring
      have h2 : 2 * ‖β‖ * ‖deriv g x₀‖ = (1 + ‖β‖ ^ 2) * M := by
        rw [hfac] at h1
        have : (1 - ‖β‖ ^ 2) * (2 * ‖β‖ * ‖deriv g x₀‖) = (1 - ‖β‖ ^ 2) * ((1 + ‖β‖ ^ 2) * M) := by linarith
        exact mul_left_cancel₀ h1mβ.ne' this
      have hsq_pos : 0 < (1 - ‖β‖) ^ 2 := sq_pos_of_pos (by linarith)
      nlinarith
    exact not_lt.mpr (le_csSup hS_bdd ⟨g, hg_mem, rfl⟩) hgt_M
  -- Invert `ψ : U → ball 0 1` via `holo_inv_differentiableOn`!
  have hψ_bij : Set.BijOn ψ U (Metric.ball 0 1) := ⟨hψ_ball, hψ_inj, hψ_surj⟩
  obtain ⟨hφ_bij, hleft, hright, _, hφ_diff, _⟩ :=
    holo_inv_differentiableOn hU_open Metric.isOpen_ball hψ_diff hψ_bij
  refine ⟨Function.invFunOn ψ U, ψ, hφ_diff, hψ_diff, hφ_bij, hψ_bij, hright, hleft, ?_⟩
  rw [← hψ_x₀]
  exact hleft x₀ hx₀

end

end Conjectures.BrownianBuriedPoints.LandingRiemannMap
