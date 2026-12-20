import Conjectures.BrownianBuriedPoints.Exposed.TopoReduce
import Conjectures.BrownianBuriedPoints.Exposed.MeanWiggly
import Conjectures.BrownianBuriedPoints.Exposed.MeanWigglyBM

open MeasureTheory ProbabilityTheory Set Topology
open Conjectures.BrownianBuriedPoints.ExcursionsBrownianBase
open Conjectures.BrownianBuriedPoints.ExposedTopoReduce
open Conjectures.BrownianBuriedPoints.ExposedMeanWiggly
open Conjectures.BrownianBuriedPoints.ExposedMeanWigglyBM
open scoped ENNReal NNReal Classical

private noncomputable def affineHomeo (c : ℝ) (hc : 0 < c) (w : ℂ) : ℂ ≃ₜ ℂ where
  toFun z := (c : ℂ) * (z - w)
  invFun u := ((c⁻¹ : ℝ) : ℂ) * u + w
  left_inv z := by
    have hc0 : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
    rw [Complex.ofReal_inv]
    field_simp [hc0]; ring
  right_inv u := by
    have hc0 : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
    rw [Complex.ofReal_inv]
    field_simp [hc0]; ring
  continuous_toFun := continuous_const.mul (continuous_id.sub continuous_const)
  continuous_invFun := (continuous_const.mul continuous_id).add continuous_const

private lemma dimH_image_affineHomeo {c : ℝ} (hc : 0 < c) (w : ℂ) (C : Set ℂ) :
    dimH (affineHomeo c hc w '' C) = dimH C := by
  have hlip_to : LipschitzWith ⟨c, hc.le⟩ (affineHomeo c hc w) := by
    intro z₁ z₂
    rw [edist_dist, edist_dist]
    have hd : dist (affineHomeo c hc w z₁) (affineHomeo c hc w z₂) = c * dist z₁ z₂ := by
      rw [Complex.dist_eq, Complex.dist_eq]
      change ‖(c : ℂ) * (z₁ - w) - (c : ℂ) * (z₂ - w)‖ = c * ‖z₁ - z₂‖
      rw [show (c : ℂ) * (z₁ - w) - (c : ℂ) * (z₂ - w) = (c : ℂ) * (z₁ - z₂) by ring,
        norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc]
    rw [hd, ENNReal.ofReal_mul hc.le, ENNReal.ofReal_eq_coe_nnreal hc.le]
    exact le_rfl
  have hlip_inv : LipschitzWith ⟨c⁻¹, inv_nonneg.mpr hc.le⟩ (affineHomeo c hc w).symm := by
    intro u₁ u₂
    rw [edist_dist, edist_dist]
    have hd : dist ((affineHomeo c hc w).symm u₁) ((affineHomeo c hc w).symm u₂) =
        c⁻¹ * dist u₁ u₂ := by
      rw [Complex.dist_eq, Complex.dist_eq]
      change ‖((c⁻¹ : ℝ) : ℂ) * u₁ + w - (((c⁻¹ : ℝ) : ℂ) * u₂ + w)‖ = c⁻¹ * ‖u₁ - u₂‖
      rw [show ((c⁻¹ : ℝ) : ℂ) * u₁ + w - (((c⁻¹ : ℝ) : ℂ) * u₂ + w) =
          ((c⁻¹ : ℝ) : ℂ) * (u₁ - u₂) by ring,
        norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hc)]
    rw [hd, ENNReal.ofReal_mul (inv_nonneg.mpr hc.le),
      ENNReal.ofReal_eq_coe_nnreal (inv_nonneg.mpr hc.le)]
    exact le_rfl
  apply le_antisymm
  · exact hlip_to.dimH_image_le C
  · have hinv_img : (affineHomeo c hc w).symm '' (affineHomeo c hc w '' C) = C := by
      ext z
      simp only [Set.mem_image]
      constructor
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        simpa using hx
      · intro hz
        exact ⟨affineHomeo c hc w z, ⟨z, hz, rfl⟩, (affineHomeo c hc w).left_inv z⟩
    calc dimH C
        = dimH ((affineHomeo c hc w).symm '' (affineHomeo c hc w '' C)) := by rw [hinv_img]
      _ ≤ dimH (affineHomeo c hc w '' C) := hlip_inv.dimH_image_le _

private lemma homeo_image_connectedComponentIn (φ : ℂ ≃ₜ ℂ) (O : Set ℂ) (y : ℂ) :
    φ '' connectedComponentIn O y = connectedComponentIn (φ '' O) (φ y) := by
  by_cases hy : y ∈ O
  · apply Set.Subset.antisymm
    · have hconn : IsConnected (φ '' connectedComponentIn O y) :=
        (isConnected_connectedComponentIn_iff.mpr hy).image φ φ.continuous.continuousOn
      exact hconn.isPreconnected.subset_connectedComponentIn
        ⟨y, mem_connectedComponentIn hy, rfl⟩
        (Set.image_mono (connectedComponentIn_subset O y))
    · intro z hz
      have hconn : IsConnected (φ.symm '' connectedComponentIn (φ '' O) (φ y)) :=
        (isConnected_connectedComponentIn_iff.mpr (Set.mem_image_of_mem φ hy)).image φ.symm
          φ.symm.continuous.continuousOn
      have hsub : φ.symm '' connectedComponentIn (φ '' O) (φ y) ⊆ O := by
        rintro _ ⟨w, hw, rfl⟩
        obtain ⟨u, huO, rfl⟩ := connectedComponentIn_subset (φ '' O) (φ y) hw
        simpa using huO
      have hmem : φ.symm z ∈ connectedComponentIn O y :=
        hconn.isPreconnected.subset_connectedComponentIn
          ⟨φ y, mem_connectedComponentIn ⟨y, hy, rfl⟩, φ.left_inv y⟩ hsub ⟨z, hz, rfl⟩
      exact ⟨φ.symm z, hmem, φ.right_inv z⟩
  · have h1 : connectedComponentIn O y = ∅ := connectedComponentIn_eq_empty hy
    have h2 : φ y ∉ φ '' O := fun ⟨u, hu, heq⟩ => hy (φ.injective heq ▸ hu)
    rw [h1, Set.image_empty, connectedComponentIn_eq_empty h2]

private lemma homeo_image_sdiff_Kset (φ : ℂ ≃ₜ ℂ) {S C : Set ℂ} (hC : C ⊆ S \ Kset S) :
    φ '' C ⊆ (φ '' S) \ Kset (φ '' S) := by
  rintro _ ⟨x, hxC, rfl⟩
  have hx := hC hxC
  have hx_exp : ∃ y : ℂ, y ∉ S ∧ x ∈ frontier (connectedComponentIn Sᶜ y) := by
    by_contra h
    exact hx.2 ⟨hx.1, h⟩
  obtain ⟨y, hyS, hx_fr⟩ := hx_exp
  refine ⟨⟨x, hx.1, rfl⟩, fun hK => hK.2 ⟨φ y, fun ⟨u, huS, heq⟩ => hyS (φ.injective heq ▸ huS), ?_⟩⟩
  have hcompl : (φ '' S)ᶜ = φ '' Sᶜ := (φ.toEquiv.image_compl S).symm
  rw [hcompl, ← homeo_image_connectedComponentIn φ Sᶜ y]
  have hfr : frontier (φ '' connectedComponentIn Sᶜ y) = φ '' frontier (connectedComponentIn Sᶜ y) := by
    rw [frontier, frontier, ← φ.image_closure, ← φ.image_interior]
    ext z
    simp only [Set.mem_sdiff, Set.mem_image]
    constructor
    · rintro ⟨⟨a, ha, rfl⟩, hnot⟩
      exact ⟨a, ⟨ha, fun hint => hnot ⟨a, hint, rfl⟩⟩, rfl⟩
    · rintro ⟨a, ⟨ha, hnot⟩, rfl⟩
      exact ⟨⟨a, ha, rfl⟩, fun ⟨b, hb, heq⟩ => hnot (φ.injective heq ▸ hb)⟩
  rw [hfr]
  exact ⟨x, hx_fr, rfl⟩

private lemma exposed_unit_of_mean_wiggly {B : ℕ} (hB20 : 20 ≤ B) {f : Ω}
    (hf : ∀ (R : ℕ) (k₀ : ℤ), ∃ N₀ : ℤ, k₀ ≤ N₀ ∧
      ∀ x ∈ Metric.closedBall (0 : ℂ) (R : ℝ), ∀ N : ℤ, N₀ ≤ N →
        ((Finset.Icc k₀ N).filter (fun k => FlatAt B f x k)).card * 12 ≤ (N - k₀).toNat)
    {C : Set ℂ} (hC_sub : C ⊆ (X f '' Set.Icc (0 : ℝ) 1) \ Kset (X f '' Set.Icc (0 : ℝ) 1))
    (hC_comp : IsCompact C) (hC_conn : IsConnected C) (hC_not_sub : ¬ C.Subsingleton) :
    ENNReal.ofReal (1 + wigglyGain (βVal B)) ≤ dimH C := by
  have hS_comp : IsCompact (X f '' Set.Icc (0 : ℝ) 1) := isCompact_Icc.image (continuous_X f)
  obtain ⟨y, hy_notS, C', hC'_sub_C, hC'_sub, hC'_comp, hC'_conn, hC'_not_sub⟩ :=
    exposed_reduce_to_single_component hS_comp hC_sub hC_comp hC_conn hC_not_sub
  set U : Set ℂ := connectedComponentIn (X f '' Set.Icc (0 : ℝ) 1)ᶜ y
  have hU_conn : IsConnected U := isConnected_connectedComponentIn_iff.mpr hy_notS
  have hU_disj : Disjoint U (X f '' Set.Icc (0 : ℝ) 1) :=
    Set.disjoint_left.mpr fun z hz => connectedComponentIn_subset _ y hz
  obtain ⟨hdiam_pos, hfar_C'⟩ :=
    exists_far_point_in_component hC'_comp hC'_not_sub (hC'_sub.trans Set.inter_subset_right)
  obtain ⟨r, hr_ball⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℂ)).mp hC'_comp.isBounded
  set R : ℕ := Nat.ceil (max 0 r)
  have hC'_ball : C' ⊆ Metric.closedBall (0 : ℂ) (R : ℝ) :=
    hr_ball.trans (Metric.closedBall_subset_closedBall ((le_max_right 0 r).trans (Nat.le_ceil _)))
  set k₀ : ℤ := max (scaleIdx (Metric.diam C')) (scaleIdx (Metric.diam C' / 3))
  obtain ⟨N₀, hk₀N₀, hN₀⟩ := hf R k₀
  let FlatPred : ℂ → ℤ → Prop := fun x s => k₀ ≤ s → FlatAt B f x s
  have hFlat_imp : ∀ (K : Set ℂ), K ⊆ C' → IsCompact K → IsConnected K →
      0 < Metric.diam K → IsFlat K (βVal B) →
      ∀ x ∈ K, FlatPred x (scaleIdx (Metric.diam K)) := by
    intro K hK_C' _hK_comp hK_conn hK_pos hK_flat x hxK hk_ge
    have hfar_K : ∀ z ∈ K, ∃ y' ∈ U, 1024 * gridStep B (scaleIdx (Metric.diam K)) ≤ dist y' z := by
      intro z hzK
      obtain ⟨y', hy'U, hy'z⟩ := hfar_C' z (hK_C' hzK)
      refine ⟨y', hy'U, ?_⟩
      have hβ : 1024 * βVal B ≤ 1 := by
        have h1 := βVal_le_inv_1048576 hB20
        have h2 : (1024 : ℝ) * (2 : ℝ) ^ (-20 : ℤ) ≤ 1 := by norm_num
        linarith
      have hk_scale : (2 : ℝ) ^ (-(scaleIdx (Metric.diam K))) ≤
          (2 : ℝ) ^ (-(scaleIdx (Metric.diam C' / 3))) :=
        zpow_le_zpow_right₀ (by norm_num) (neg_le_neg ((le_max_right _ _).trans hk_ge))
      have hbound3 : (2 : ℝ) ^ (-(scaleIdx (Metric.diam C' / 3))) < Metric.diam C' / 3 :=
        (scaleIdx_bounds (by positivity : 0 < Metric.diam C' / 3)).1
      have hstep : 1024 * gridStep B (scaleIdx (Metric.diam K)) ≤ Metric.diam C' / 3 := by
        unfold gridStep scaleR
        calc 1024 * (βVal B * (2 : ℝ) ^ (-(scaleIdx (Metric.diam K))))
            = (1024 * βVal B) * (2 : ℝ) ^ (-(scaleIdx (Metric.diam K))) := by ring
          _ ≤ 1 * (2 : ℝ) ^ (-(scaleIdx (Metric.diam C' / 3))) :=
              mul_le_mul hβ hk_scale (by positivity) (by norm_num)
          _ ≤ Metric.diam C' / 3 := by linarith
      exact hstep.trans hy'z
    exact flat_continuum_imp_flatAt hB20 hU_conn hU_disj (hK_C'.trans hC'_sub)
      hK_conn hK_pos hK_flat hfar_K x hxK
  have hdens : ∀ x ∈ C', ∀ N : ℤ, N₀ ≤ N →
      ((Finset.Icc k₀ N).filter (fun s => FlatPred x s)).card * 12 ≤ (N - k₀).toNat := by
    intro x hxC' N hN
    have hfeq : (Finset.Icc k₀ N).filter (fun s => FlatPred x s) =
        (Finset.Icc k₀ N).filter (fun s => FlatAt B f x s) := by
      refine Finset.filter_congr fun s hs => ?_
      have hk₀s : k₀ ≤ s := (Finset.mem_Icc.mp hs).1
      exact ⟨fun h => h hk₀s, fun h _ => h⟩
    rw [hfeq]
    exact hN₀ x (hC'_ball hxC') N hN
  have hle_k₀ : scaleIdx (Metric.diam C') ≤ k₀ := le_max_left _ _
  have hdim_C' := mean_wiggly_dimH_ge (βVal_pos B) (βVal_le_sixteenth hB20)
    hC'_comp hC'_conn hC'_not_sub FlatPred hFlat_imp hle_k₀ hk₀N₀
    (fun x hx N hN => by convert hdens x hx N hN)
  exact hdim_C'.trans (dimH_mono hC'_sub_C)

theorem Conjectures.BrownianBuriedPoints.Exposed : (by
  classical
  exact
    let F := ContinuousMap NNReal ℝ
    let Ω := F × F
    let X (f : Ω) (t : ℝ) : ℂ := (f.1 t.toNNReal : ℂ) + (f.2 t.toNNReal : ℂ) * Complex.I
    let I := Set.Icc (0:ℝ) 1
    let T (f : Ω) (u : ℝ) := X f '' Set.Icc 0 u
    let K (S : Set ℂ) := S \ {x | ∃ y : ℂ, y ∉ S ∧ x ∈ frontier (connectedComponentIn Sᶜ y)}
    let D (f : Ω) (u : ℝ) := connectedComponentIn (K (T f u))
    let E : Set Ω := {f | ¬IsTotallyDisconnected (K (T f 1))}
    let L := (MeasureTheory.volume : MeasureTheory.Measure ℝ)
    ∀ P : MeasureTheory.Measure F, MeasureTheory.IsProbabilityMeasure P →
    ProbabilityTheory.IsBrownianReal (fun t (x : F) => x t) P →
    let μ := P.prod P
    ∃ g : ℝ, 0 < g ∧ ∀ᶠ f in MeasureTheory.ae μ,
    ∀ a b : ℝ, 0 ≤ a → a < b → let S := X f '' Set.Icc a b
    ∀ C : Set ℂ, C ⊆ S \ K S → IsCompact C → IsConnected C → ¬ C.Subsingleton →
    ENNReal.ofReal (1+g) ≤ dimH C) := by
  classical
  dsimp only
  intro P hP hB
  have hB_pre : IsPreBrownianReal (fun t (x : F) => x t) P := hB.toIsPreBrownianReal
  obtain ⟨B, hB20, hae_unit⟩ := ae_mean_wiggly_unit hB_pre
  refine ⟨wigglyGain (βVal B), wigglyGain_pos (βVal_pos B) (βVal_le_sixteenth hB20), ?_⟩
  let GoodUnit : Set Ω :=
    {g : Ω | ∀ (R : ℕ) (k₀ : ℤ), ∃ N₀ : ℤ, k₀ ≤ N₀ ∧
      ∀ x ∈ Metric.closedBall (0 : ℂ) (R : ℝ), ∀ N : ℤ, N₀ ≤ N →
        ((Finset.Icc k₀ N).filter (fun k => FlatAt B g x k)).card * 12 ≤ (N - k₀).toNat}
  have hae_rat : ∀ᵐ f ∂(P.prod P), ∀ (p q : ℚ), (0 : ℚ) ≤ p → p < q →
      scaleMap2 (((q : ℝ) - (p : ℝ)).toNNReal) (shiftMap2 ((p : ℝ).toNNReal) f) ∈ GoodUnit := by
    rw [ae_all_iff]
    intro p
    rw [ae_all_iff]
    intro q
    by_cases hpq : (0 : ℚ) ≤ p ∧ p < q
    · have hs_pos : (0 : ℝ) < (q : ℝ) - (p : ℝ) := by
        have : (p : ℝ) < (q : ℝ) := by exact_mod_cast hpq.2
        linarith
      have hs_ne0 : ((q : ℝ) - (p : ℝ)).toNNReal ≠ 0 := by
        intro h0
        have : (((q : ℝ) - (p : ℝ)).toNNReal : ℝ) = 0 := by simp [h0]
        rw [Real.coe_toNNReal _ hs_pos.le] at this
        linarith
      have hmp : MeasurePreserving
          (scaleMap2 (((q : ℝ) - (p : ℝ)).toNNReal) ∘ shiftMap2 ((p : ℝ).toNNReal))
          (P.prod P) (P.prod P) :=
        (measurePreserving_scaleMap2 hB_pre hs_ne0).comp
          (measurePreserving_shiftMap2 hB_pre ((p : ℝ).toNNReal))
      have hae_pq := hmp.quasiMeasurePreserving.ae hae_unit
      filter_upwards [hae_pq] with f hf _ _
      exact hf
    · filter_upwards with f hp hlt
      exact (hpq ⟨hp, hlt⟩).elim
  filter_upwards [hae_rat] with f hf a b ha hab C hC_sub hC_comp hC_conn hC_not_sub
  obtain ⟨p, q, hp0, hpq, C₁, hC₁_sub_C, hC₁_sub, hC₁_comp, hC₁_conn, hC₁_not_sub⟩ :=
    exposed_reduce_to_rat_interval (continuous_X f) ha hab hC_sub hC_comp hC_conn hC_not_sub
  have hpR0 : (0 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp0
  have hpqR : (p : ℝ) < (q : ℝ) := by exact_mod_cast hpq
  set sR : ℝ := (q : ℝ) - (p : ℝ)
  have hsR_pos : 0 < sR := sub_pos.mpr hpqR
  set p0 : ℝ≥0 := (p : ℝ).toNNReal
  set s0 : ℝ≥0 := sR.toNNReal
  have hp0_coe : (p0 : ℝ) = (p : ℝ) := Real.coe_toNNReal _ hpR0
  have hs0_coe : (s0 : ℝ) = sR := Real.coe_toNNReal _ hsR_pos.le
  set g : Ω := scaleMap2 s0 (shiftMap2 p0 f)
  have hg_good : g ∈ GoodUnit := hf p q hp0 hpq
  set c : ℝ := (Real.sqrt sR)⁻¹
  have hc_pos : 0 < c := inv_pos.mpr (Real.sqrt_pos.mpr hsR_pos)
  let φ : ℂ ≃ₜ ℂ := affineHomeo c hc_pos (X f (p : ℝ))
  have htrace_eq : X g '' Set.Icc (0 : ℝ) 1 = φ '' (X f '' Set.Icc (p : ℝ) (q : ℝ)) := by
    ext z
    simp only [Set.mem_image]
    constructor
    · rintro ⟨u, hu, rfl⟩
      refine ⟨X f ((p : ℝ) + sR * u), ⟨(p : ℝ) + sR * u, ⟨by nlinarith [hu.1], by nlinarith [hu.2]⟩, rfl⟩, ?_⟩
      change (c : ℂ) * (X f ((p : ℝ) + sR * u) - X f (p : ℝ)) = X g u
      dsimp only [g]
      rw [X_scaleMap2 s0 (shiftMap2 p0 f) hu.1, hs0_coe,
        X_shiftMap2 p0 f (mul_nonneg hsR_pos.le hu.1), hp0_coe]
      dsimp only [c]; rw [Complex.ofReal_inv]
    · rintro ⟨_, ⟨t, ⟨ht1, ht2⟩, rfl⟩, rfl⟩
      set u : ℝ := (t - (p : ℝ)) / sR
      have hu : u ∈ Set.Icc (0 : ℝ) 1 := by
        refine ⟨div_nonneg (sub_nonneg.mpr ht1) hsR_pos.le,
          (div_le_one hsR_pos).mpr (by dsimp only [sR]; linarith)⟩
      refine ⟨u, hu, ?_⟩
      dsimp only [g]
      rw [X_scaleMap2 s0 (shiftMap2 p0 f) hu.1, hs0_coe,
        X_shiftMap2 p0 f (mul_nonneg hsR_pos.le hu.1), hp0_coe]
      have htu : (p : ℝ) + sR * u = t := by
        dsimp only [u]; field_simp [hsR_pos.ne']; ring
      rw [htu]
      change ((Real.sqrt sR : ℂ)⁻¹) * (X f t - X f (p : ℝ)) = (c : ℂ) * (X f t - X f (p : ℝ))
      dsimp only [c]; rw [Complex.ofReal_inv]
  have hC₂_sub : φ '' C₁ ⊆ (X g '' Set.Icc (0 : ℝ) 1) \ Kset (X g '' Set.Icc (0 : ℝ) 1) := by
    rw [htrace_eq]
    exact homeo_image_sdiff_Kset φ hC₁_sub
  have hC₂_comp : IsCompact (φ '' C₁) := hC₁_comp.image φ.continuous
  have hC₂_conn : IsConnected (φ '' C₁) := hC₁_conn.image φ φ.continuous.continuousOn
  have hC₂_not_sub : ¬ (φ '' C₁).Subsingleton := by
    intro hsub
    apply hC₁_not_sub
    intro x hx y hy
    exact φ.injective (hsub ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩)
  have hdim₂ := exposed_unit_of_mean_wiggly hB20 hg_good hC₂_sub hC₂_comp hC₂_conn hC₂_not_sub
  rw [dimH_image_affineHomeo hc_pos (X f (p : ℝ)) C₁] at hdim₂
  exact hdim₂.trans (dimH_mono hC₁_sub_C)
