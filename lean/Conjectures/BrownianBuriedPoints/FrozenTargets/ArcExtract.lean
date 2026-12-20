import Conjectures.BrownianBuriedPoints.FrozenTargets.Defs
import Mathlib.Order.CountableDenseLinearOrder
import Mathlib.Order.Zorn
import Mathlib.Topology.UniformSpace.HeineCantor

namespace Conjectures.BrownianBuriedPoints.FrozenTargets

open Set Topology Filter
open Conjectures.BrownianBuriedPoints.ExcursionsBrownianBase
open scoped Classical

noncomputable section

/-! ### Part 1: Paths, Peano local path-connectedness, and metric separation lift -/

lemma zero_mem_I_unit : (0 : ℝ) ∈ I_unit := ⟨le_rfl, zero_le_one⟩

lemma one_mem_I_unit : (1 : ℝ) ∈ I_unit := ⟨zero_le_one, le_rfl⟩

/-- Concatenation of two paths on `[0, 1]`. -/
def pathConcat (γ₁ γ₂ : ℝ → ℂ) (t : ℝ) : ℂ :=
  if t ≤ (1 : ℝ) / 2 then γ₁ (2 * t) else γ₂ (2 * t - 1)

lemma pathConcat_zero (γ₁ γ₂ : ℝ → ℂ) : pathConcat γ₁ γ₂ 0 = γ₁ 0 := by
  simp [pathConcat]

lemma pathConcat_one (γ₁ γ₂ : ℝ → ℂ) : pathConcat γ₁ γ₂ 1 = γ₂ 1 := by
  unfold pathConcat
  rw [ite_eq_right_iff.mpr (fun h => absurd h (by norm_num))]
  norm_num

lemma pathConcat_continuousOn {γ₁ γ₂ : ℝ → ℂ}
    (h₁ : ContinuousOn γ₁ I_unit) (h₂ : ContinuousOn γ₂ I_unit) (hjoin : γ₁ 1 = γ₂ 0) :
    ContinuousOn (pathConcat γ₁ γ₂) I_unit := by
  have hcov : I_unit = Set.Icc (0 : ℝ) (1 / 2) ∪ Set.Icc (1 / 2) 1 := by
    ext t
    simp only [I_unit, Set.mem_Icc, Set.mem_union]
    constructor
    · rintro ⟨h0, h1⟩
      rcases le_total t (1 / 2) with ht | ht
      · exact Or.inl ⟨h0, ht⟩
      · exact Or.inr ⟨ht, h1⟩
    · rintro (⟨h0, h1⟩ | ⟨h0, h1⟩) <;> constructor <;> linarith
  rw [hcov]
  refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Icc
  · have hcongr : Set.EqOn (pathConcat γ₁ γ₂) (fun t => γ₁ (2 * t)) (Set.Icc 0 (1 / 2)) := by
      intro t ht
      unfold pathConcat
      exact ite_eq_left_iff.mpr (fun h => absurd ht.2 h)
    refine (h₁.comp (by fun_prop : Continuous fun t : ℝ => 2 * t).continuousOn ?_).congr hcongr
    intro t ht
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  · have hcongr : Set.EqOn (pathConcat γ₁ γ₂) (fun t => γ₂ (2 * t - 1)) (Set.Icc (1 / 2) 1) := by
      intro t ht
      unfold pathConcat
      split_ifs with hle
      · have ht_eq : t = 1 / 2 := le_antisymm hle ht.1
        subst ht_eq
        norm_num [hjoin]
      · rfl
    refine (h₂.comp (by fun_prop : Continuous fun t : ℝ => 2 * t - 1).continuousOn ?_).congr hcongr
    intro t ht
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩

lemma pathConcat_image_subset (γ₁ γ₂ : ℝ → ℂ) :
    pathConcat γ₁ γ₂ '' I_unit ⊆ γ₁ '' I_unit ∪ γ₂ '' I_unit := by
  rintro z ⟨t, ht, rfl⟩
  unfold pathConcat
  split_ifs with hle
  · exact Or.inl ⟨2 * t, ⟨by linarith [ht.1], by linarith⟩, rfl⟩
  · exact Or.inr ⟨2 * t - 1, ⟨by linarith, by linarith [ht.2]⟩, rfl⟩

private lemma pathConcat_mapsTo {γ₁ γ₂ : ℝ → ℂ} {S : Set ℂ}
    (h₁ : Set.MapsTo γ₁ I_unit S) (h₂ : Set.MapsTo γ₂ I_unit S) :
    Set.MapsTo (pathConcat γ₁ γ₂) I_unit S := by
  intro t ht
  have hz := pathConcat_image_subset γ₁ γ₂ ⟨t, ht, rfl⟩
  rcases hz with ⟨s, hs, hsq⟩ | ⟨s, hs, hsq⟩
  · rw [← hsq]; exact h₁ hs
  · rw [← hsq]; exact h₂ hs

/-- Reverse of a path on `[0, 1]`. -/
def pathRev (γ : ℝ → ℂ) (t : ℝ) : ℂ := γ (1 - t)

lemma pathRev_continuousOn {γ : ℝ → ℂ} (hγ : ContinuousOn γ I_unit) :
    ContinuousOn (pathRev γ) I_unit := by
  refine hγ.comp (continuous_const.sub continuous_id).continuousOn ?_
  intro t ht
  exact ⟨by linarith [ht.2], by linarith [ht.1]⟩

private lemma pathRev_mapsTo {γ : ℝ → ℂ} {S : Set ℂ} (hγ : Set.MapsTo γ I_unit S) :
    Set.MapsTo (pathRev γ) I_unit S := by
  intro t ht
  exact hγ ⟨by linarith [ht.2], by linarith [ht.1]⟩

/-- Affine reparametrization of a path onto `[a, b]`. -/
def pathSub (γ : ℝ → ℂ) (a b t : ℝ) : ℂ :=
  γ ((1 - t) * a + t * b)

lemma pathSub_zero (γ : ℝ → ℂ) (a b : ℝ) : pathSub γ a b 0 = γ a := by
  simp [pathSub]

lemma pathSub_one (γ : ℝ → ℂ) (a b : ℝ) : pathSub γ a b 1 = γ b := by
  simp [pathSub]

lemma pathSub_continuousOn {γ : ℝ → ℂ} {a b : ℝ}
    (ha : a ∈ I_unit) (hb : b ∈ I_unit) (hγ : ContinuousOn γ I_unit) :
    ContinuousOn (pathSub γ a b) I_unit := by
  refine hγ.comp ?_ ?_
  · fun_prop
  · intro t ht
    refine ⟨?_, ?_⟩
    · nlinarith [ht.1, ht.2, ha.1, hb.1]
    · nlinarith [ht.1, ht.2, ha.2, hb.2]

lemma pathSub_mapsTo_Icc {γ : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b) :
    Set.MapsTo (pathSub γ a b) I_unit (γ '' Set.Icc a b) := by
  intro t ht
  exact ⟨(1 - t) * a + t * b, ⟨by nlinarith [ht.1, ht.2], by nlinarith [ht.1, ht.2]⟩, rfl⟩

/-- Path reachability inside a planar set `O`. -/
def PathIn (O : Set ℂ) (x y : ℂ) : Prop :=
  ∃ γ : ℝ → ℂ, ContinuousOn γ I_unit ∧ Set.MapsTo γ I_unit O ∧ γ 0 = x ∧ γ 1 = y

lemma PathIn.refl {O : Set ℂ} {x : ℂ} (hx : x ∈ O) : PathIn O x x :=
  ⟨fun _ => x, continuousOn_const, fun _ _ => hx, rfl, rfl⟩

lemma PathIn.symm {O : Set ℂ} {x y : ℂ} (h : PathIn O x y) : PathIn O y x := by
  rcases h with ⟨γ, hc, hm, h0, h1⟩
  exact ⟨pathRev γ, pathRev_continuousOn hc, pathRev_mapsTo hm, by simp [pathRev, h1], by simp [pathRev, h0]⟩

lemma PathIn.trans {O : Set ℂ} {x y z : ℂ} (h₁ : PathIn O x y) (h₂ : PathIn O y z) :
    PathIn O x z := by
  rcases h₁ with ⟨γ₁, hc₁, hm₁, h0₁, h1₁⟩
  rcases h₂ with ⟨γ₂, hc₂, hm₂, h0₂, h1₂⟩
  exact ⟨pathConcat γ₁ γ₂, pathConcat_continuousOn hc₁ hc₂ (h1₁.trans h0₂.symm),
    pathConcat_mapsTo hm₁ hm₂, by rw [pathConcat_zero, h0₁], by rw [pathConcat_one, h1₂]⟩

lemma PathIn.mono {O₁ O₂ : Set ℂ} {x y : ℂ} (hsub : O₁ ⊆ O₂) (h : PathIn O₁ x y) :
    PathIn O₂ x y := by
  rcases h with ⟨γ, hc, hm, h0, h1⟩
  exact ⟨γ, hc, hm.mono_right hsub, h0, h1⟩

lemma PathIn.left_mem {O : Set ℂ} {x y : ℂ} (h : PathIn O x y) : x ∈ O := by
  rcases h with ⟨γ, _, hm, h0, _⟩
  exact h0 ▸ hm zero_mem_I_unit

lemma PathIn.right_mem {O : Set ℂ} {x y : ℂ} (h : PathIn O x y) : y ∈ O := by
  rcases h with ⟨γ, _, hm, _, h1⟩
  exact h1 ▸ hm one_mem_I_unit

/-- Path component of `x` in `O`. -/
def pathComp (O : Set ℂ) (x : ℂ) : Set ℂ :=
  {y | PathIn O x y}

def IsPathComp (O W : Set ℂ) : Prop :=
  ∃ x ∈ O, W = pathComp O x

lemma pathComp_subset {O : Set ℂ} {x : ℂ} : pathComp O x ⊆ O :=
  fun _ hy => hy.right_mem

lemma mem_pathComp_self {O : Set ℂ} {x : ℂ} (hx : x ∈ O) : x ∈ pathComp O x :=
  PathIn.refl hx

lemma pathComp_eq_of_mem {O : Set ℂ} {x y : ℂ} (hy : y ∈ pathComp O x) :
    pathComp O y = pathComp O x := by
  ext z
  exact ⟨fun hz => hy.trans hz, fun hz => hy.symm.trans hz⟩

lemma IsPathComp.eq_or_disjoint {O W₁ W₂ : Set ℂ}
    (h₁ : IsPathComp O W₁) (h₂ : IsPathComp O W₂) :
    W₁ = W₂ ∨ Disjoint W₁ W₂ := by
  by_cases hne : (W₁ ∩ W₂).Nonempty
  · left
    rcases hne with ⟨z, hz₁, hz₂⟩
    rcases h₁ with ⟨x₁, _, rfl⟩
    rcases h₂ with ⟨x₂, _, rfl⟩
    rw [← pathComp_eq_of_mem hz₁, pathComp_eq_of_mem hz₂]
  · right
    exact Set.not_nonempty_iff_eq_empty.mp hne |> Set.disjoint_iff_inter_eq_empty.mpr

lemma IsPathComp.pathIn {O W : Set ℂ} (hW : IsPathComp O W) {a b : ℂ}
    (ha : a ∈ W) (hb : b ∈ W) : PathIn W a b := by
  rcases hW with ⟨x, _, rfl⟩
  have hab : PathIn O a b := ha.symm.trans hb
  rcases hab with ⟨γ, hc, hm, h0, h1⟩
  refine ⟨γ, hc, ?_, h0, h1⟩
  intro t ht
  have hat : PathIn O a (γ t) := by
    refine ⟨pathSub γ 0 t, pathSub_continuousOn zero_mem_I_unit ht hc, ?_, ?_, ?_⟩
    · intro s hs
      exact hm ⟨by nlinarith [hs.1, hs.2, ht.1], by nlinarith [hs.1, hs.2, ht.2]⟩
    · simp [pathSub, h0]
    · simp [pathSub]
  exact ha.trans hat

/-- Local path-connectedness of any Peano continuum `S = X_c '' [0, u]`. -/
lemma peano_local_path_nhds {X_c : ℝ → ℂ} (hX : Continuous X_c) {u : ℝ} (hu : 0 ≤ u)
    {x : ℂ} (hx : x ∈ X_c '' Set.Icc (0 : ℝ) u) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : Set ℂ, ∃ δ : ℝ, 0 < δ ∧
      N ⊆ (X_c '' Set.Icc (0 : ℝ) u) ∩ Metric.ball x ε ∧
      (X_c '' Set.Icc (0 : ℝ) u) ∩ Metric.ball x δ ⊆ N ∧
      ∀ y ∈ N, PathIn N x y := by
  set S := X_c '' Set.Icc (0 : ℝ) u
  have huc : UniformContinuousOn X_c (Set.Icc (0 : ℝ) u) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hX.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  rcases huc ε hε with ⟨η, hη, hη_dist⟩
  obtain ⟨M, hM⟩ := exists_nat_gt (u / η)
  have hMpos : 0 < M + 1 := Nat.succ_pos M
  set m : ℕ := M + 1
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hMpos
  have hu_div : u / (m : ℝ) < η := by
    rw [div_lt_iff₀ hm_pos]
    have h1 : u / η < (m : ℝ) := lt_trans hM (by exact_mod_cast Nat.lt_succ_self M)
    have h2 : u < (m : ℝ) * η := (div_lt_iff₀ hη).mp h1
    linarith
  let I : Fin m → Set ℝ := fun j =>
    Set.Icc ((j : ℝ) * u / (m : ℝ)) (((j : ℝ) + 1) * u / (m : ℝ))
  let K : Fin m → Set ℂ := fun j => X_c '' I j
  have hI_sub : ∀ j : Fin m, I j ⊆ Set.Icc (0 : ℝ) u := by
    intro j t ht
    refine ⟨?_, ?_⟩
    · have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg _
      have h0 : 0 ≤ (j : ℝ) * u / (m : ℝ) := div_nonneg (mul_nonneg hj0 hu) hm_pos.le
      exact le_trans h0 ht.1
    · have hj1 : (j : ℝ) + 1 ≤ (m : ℝ) := by
        exact_mod_cast Nat.succ_le_of_lt j.isLt
      have h1 : ((j : ℝ) + 1) * u / (m : ℝ) ≤ u := by
        rw [div_le_iff₀ hm_pos]
        nlinarith
      exact le_trans ht.2 h1
  have hI_cov : Set.Icc (0 : ℝ) u ⊆ ⋃ j : Fin m, I j := by
    intro t ht
    by_cases hu0 : u = 0
    · have ht0 : t = 0 := le_antisymm (hu0 ▸ ht.2) ht.1
      refine Set.mem_iUnion.mpr ⟨⟨0, hMpos⟩, ?_⟩
      simp [I, hu0, ht0]
    · have hupos : 0 < u := lt_of_le_of_ne hu (Ne.symm hu0)
      by_cases htu : t = u
      · refine Set.mem_iUnion.mpr ⟨⟨M, Nat.lt_succ_self M⟩, ?_⟩
        refine ⟨?_, ?_⟩
        · rw [htu, div_le_iff₀ hm_pos]
          have : (M : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.le_succ M
          change (M : ℝ) * u ≤ u * (m : ℝ)
          nlinarith
        · rw [htu]
          have hm_eq : ((M : ℝ) + 1) = (m : ℝ) := by simp [m]
          rw [hm_eq, mul_div_cancel_left₀ u hm_pos.ne']
      · have hlt : t < u := lt_of_le_of_ne ht.2 htu
        set k : ℕ := Nat.floor (t * (m : ℝ) / u)
        have hnonneg : 0 ≤ t * (m : ℝ) / u := div_nonneg (mul_nonneg ht.1 hm_pos.le) hupos.le
        have hkl : k < m := by
          have hk1 : (k : ℝ) ≤ t * (m : ℝ) / u := Nat.floor_le hnonneg
          have hk2 : t * (m : ℝ) / u < (m : ℝ) := by
            rw [div_lt_iff₀ hupos]
            nlinarith
          exact_mod_cast lt_of_le_of_lt hk1 hk2
        refine Set.mem_iUnion.mpr ⟨⟨k, hkl⟩, ?_, ?_⟩
        · rw [div_le_iff₀ hm_pos]
          have hk1 : (k : ℝ) ≤ t * (m : ℝ) / u := Nat.floor_le hnonneg
          have := (le_div_iff₀ hupos).mp hk1
          linarith
        · rw [le_div_iff₀ hm_pos]
          have hk2 : t * (m : ℝ) / u < (k : ℝ) + 1 := Nat.lt_floor_add_one _
          have := (div_lt_iff₀ hupos).mp hk2
          linarith
  let good : Finset (Fin m) := Finset.univ.filter (fun j => x ∈ K j)
  let bad : Finset (Fin m) := Finset.univ.filter (fun j => x ∉ K j)
  let N : Set ℂ := ⋃ j ∈ good, K j
  let C : Set ℂ := ⋃ j ∈ bad, K j
  have hC_closed : IsClosed C := by
    refine isClosed_biUnion_finset fun j _ => ?_
    exact (isCompact_Icc.image hX).isClosed
  have hx_not_C : x ∉ C := by
    simp only [C, Set.mem_iUnion, bad, Finset.mem_filter, Finset.mem_univ, true_and, not_exists]
    intro j hj
    exact hj
  have hopen_C : IsOpen Cᶜ := hC_closed.isOpen_compl
  rcases Metric.isOpen_iff.mp hopen_C x hx_not_C with ⟨δ, hδ, hδ_sub⟩
  refine ⟨N, δ, hδ, ?_, ?_, ?_⟩
  · intro y hy
    simp only [N, Set.mem_iUnion, good, Finset.mem_filter, Finset.mem_univ, true_and] at hy
    rcases hy with ⟨j, hxj, hyj⟩
    rcases hxj with ⟨s, hs, rfl⟩
    rcases hyj with ⟨t, ht, rfl⟩
    refine ⟨⟨t, hI_sub j ht, rfl⟩, ?_⟩
    rw [Metric.mem_ball]
    refine hη_dist t (hI_sub j ht) s (hI_sub j hs) ?_
    rw [Real.dist_eq, abs_lt]
    have hdiff : ((j : ℝ) + 1) * u / (m : ℝ) - (j : ℝ) * u / (m : ℝ) = u / (m : ℝ) := by ring
    constructor <;> linarith [hs.1, hs.2, ht.1, ht.2]
  · intro z ⟨hzS, hzball⟩
    rcases hzS with ⟨t, ht, rfl⟩
    rcases Set.mem_iUnion.mp (hI_cov ht) with ⟨j, htj⟩
    have hzK : X_c t ∈ K j := ⟨t, htj, rfl⟩
    have hxj : x ∈ K j := by
      by_contra hnot
      have hzC : X_c t ∈ C := by
        simp only [C, Set.mem_iUnion, bad, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨j, hnot, hzK⟩
      exact hδ_sub hzball hzC
    simp only [N, Set.mem_iUnion, good, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨j, hxj, hzK⟩
  · intro y hy
    simp only [N, Set.mem_iUnion, good, Finset.mem_filter, Finset.mem_univ, true_and] at hy
    rcases hy with ⟨j, hxj, hyj⟩
    rcases hxj with ⟨s, hs, hxs⟩
    rcases hyj with ⟨t, ht, hyt⟩
    refine ⟨fun r => X_c ((1 - r) * s + r * t), ?_, ?_, ?_, ?_⟩
    · exact (hX.comp (by fun_prop)).continuousOn
    · intro r hr
      simp only [N, Set.mem_iUnion, good, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨j, ⟨s, hs, hxs⟩, (1 - r) * s + r * t, ?_, rfl⟩
      exact ⟨by nlinarith [hr.1, hr.2, hs.1, ht.1], by nlinarith [hr.1, hr.2, hs.2, ht.2]⟩
    · simp [hxs]
    · simp [hyt]

/-- Path-components of a relatively open subset `O = S \ F` (`F` closed) of a Peano continuum
    are relatively open in `S`. -/
lemma peano_pathComp_relOpen {X_c : ℝ → ℂ} (hX : Continuous X_c) {u : ℝ} (hu : 0 ≤ u)
    {F : Set ℂ} (hF : IsClosed F) {x : ℂ} :
    ∀ y ∈ pathComp ((X_c '' Set.Icc (0 : ℝ) u) \ F) x,
      ∃ δ : ℝ, 0 < δ ∧
        (X_c '' Set.Icc (0 : ℝ) u) ∩ Metric.ball y δ ⊆
          pathComp ((X_c '' Set.Icc (0 : ℝ) u) \ F) x := by
  intro y hy
  have hyO : y ∈ (X_c '' Set.Icc (0 : ℝ) u) \ F := hy.right_mem
  rcases Metric.isOpen_iff.mp hF.isOpen_compl y hyO.2 with ⟨ε, hε, hεF⟩
  rcases peano_local_path_nhds hX hu hyO.1 hε with ⟨N, δ, hδ, hNsub, hballN, hNpath⟩
  refine ⟨δ, hδ, ?_⟩
  intro z hz
  have hzN : z ∈ N := hballN hz
  have hN_in_O : N ⊆ (X_c '' Set.Icc (0 : ℝ) u) \ F := by
    intro w hw
    exact ⟨(hNsub hw).1, hεF (hNsub hw).2⟩
  exact hy.trans ((hNpath z hzN).mono hN_in_O)

/-- Metric separation lift: two relatively separated sets `U₀, V₀ ⊆ ℂ` extend to disjoint open
    sets `U, V ⊆ ℂ`. -/
lemma exists_disjoint_open_of_sep {U₀ V₀ : Set ℂ}
    (hU₀ : ∀ x ∈ U₀, ∃ r : ℝ, 0 < r ∧ Disjoint (Metric.ball x r) V₀)
    (hV₀ : ∀ y ∈ V₀, ∃ s : ℝ, 0 < s ∧ Disjoint (Metric.ball y s) U₀) :
    ∃ U V : Set ℂ, IsOpen U ∧ IsOpen V ∧ Disjoint U V ∧ U₀ ⊆ U ∧ V₀ ⊆ V := by
  choose r hr_pos hr_disj using hU₀
  choose s hs_pos hs_disj using hV₀
  refine ⟨⋃ (x : ℂ) (hx : x ∈ U₀), Metric.ball x (r x hx / 2),
    ⋃ (y : ℂ) (hy : y ∈ V₀), Metric.ball y (s y hy / 2), ?_, ?_, ?_, ?_, ?_⟩
  · exact isOpen_iUnion fun _ => isOpen_iUnion fun _ => Metric.isOpen_ball
  · exact isOpen_iUnion fun _ => isOpen_iUnion fun _ => Metric.isOpen_ball
  · rw [Set.disjoint_left]
    intro z hzU hzV
    simp only [Set.mem_iUnion] at hzU hzV
    rcases hzU with ⟨x, hx, hzx⟩
    rcases hzV with ⟨y, hy, hzy⟩
    rw [Metric.mem_ball] at hzx hzy
    rcases le_total (r x hx) (s y hy) with hrs | hsr
    · have hxy : x ∈ Metric.ball y (s y hy) := by
        rw [Metric.mem_ball]
        calc dist x y ≤ dist x z + dist z y := dist_triangle x z y
          _ = dist z x + dist z y := by rw [dist_comm x z]
          _ < r x hx / 2 + s y hy / 2 := add_lt_add hzx hzy
          _ ≤ s y hy := by linarith
      exact Set.disjoint_left.mp (hs_disj y hy) hxy hx
    · have hyx : y ∈ Metric.ball x (r x hx) := by
        rw [Metric.mem_ball]
        calc dist y x ≤ dist y z + dist z x := dist_triangle y z x
          _ = dist z y + dist z x := by rw [dist_comm y z]
          _ < s y hy / 2 + r x hx / 2 := add_lt_add hzy hzx
          _ ≤ r x hx := by linarith
      exact Set.disjoint_left.mp (hr_disj x hx) hyx hy
  · intro x hx
    simp only [Set.mem_iUnion]
    exact ⟨x, hx, Metric.mem_ball_self (half_pos (hr_pos x hx))⟩
  · intro y hy
    simp only [Set.mem_iUnion]
    exact ⟨y, hy, Metric.mem_ball_self (half_pos (hs_pos y hy))⟩

/-! ### Part 2: Injective arc extraction from any continuous path with distinct endpoints -/

private def ValidClosed (γ : ℝ → ℂ) (K : Set ℝ) : Prop :=
  IsClosed K ∧ K ⊆ I_unit ∧ (0 : ℝ) ∈ K ∧ (1 : ℝ) ∈ K ∧
    ∀ a ∈ K, ∀ b ∈ K, a < b → Set.Ioo a b ∩ K = ∅ → γ a = γ b

private lemma validClosed_I_unit (γ : ℝ → ℂ) : ValidClosed γ I_unit := by
  refine ⟨isClosed_Icc, Subset.rfl, zero_mem_I_unit, one_mem_I_unit, ?_⟩
  intro a ha b hb hab hemp
  have hmid : (a + b) / 2 ∈ Set.Ioo a b ∩ I_unit :=
    ⟨⟨by linarith, by linarith⟩, ⟨by linarith [ha.1, hb.1], by linarith [ha.2, hb.2]⟩⟩
  rw [hemp] at hmid
  exact hmid.elim

private lemma exists_minimal_validClosed {γ : ℝ → ℂ} (hγ : ContinuousOn γ I_unit) :
    ∃ K : Set ℝ, Minimal (ValidClosed γ) K := by
  obtain ⟨K, _, hmin⟩ := zorn_superset_nonempty {K | ValidClosed γ K}
    (fun c hcS hchain hne => by
      refine ⟨⋂₀ c, ?_, fun s hs => Set.sInter_subset_of_mem hs⟩
      rcases hne with ⟨K₁, hK₁c⟩
      have hK₁ := hcS hK₁c
      refine ⟨isClosed_sInter fun s hs => (hcS hs).1,
        (Set.sInter_subset_of_mem hK₁c).trans hK₁.2.1,
        Set.mem_sInter.mpr fun s hs => (hcS hs).2.2.1,
        Set.mem_sInter.mpr fun s hs => (hcS hs).2.2.2.1, ?_⟩
      intro a ha b hb hab hemp
      have haI : a ∈ I_unit := hK₁.2.1 (Set.mem_sInter.mp ha K₁ hK₁c)
      have hbI : b ∈ I_unit := hK₁.2.1 (Set.mem_sInter.mp hb K₁ hK₁c)
      refine eq_of_forall_dist_le fun ε hε => le_of_lt ?_
      have hca := Metric.continuousOn_iff.mp hγ a haI (ε / 2) (half_pos hε)
      have hcb := Metric.continuousOn_iff.mp hγ b hbI (ε / 2) (half_pos hε)
      rcases hca with ⟨δ₁, hδ₁, hδ₁_spec⟩
      rcases hcb with ⟨δ₂, hδ₂, hδ₂_spec⟩
      set η : ℝ := min (min (δ₁ / 2) (δ₂ / 2)) ((b - a) / 3)
      have hη : 0 < η := lt_min (lt_min (half_pos hδ₁) (half_pos hδ₂)) (by linarith)
      have hη_le1 : η ≤ δ₁ / 2 := le_trans (min_le_left _ _) (min_le_left _ _)
      have hη_le2 : η ≤ δ₂ / 2 := le_trans (min_le_left _ _) (min_le_right _ _)
      have hη_le3 : η ≤ (b - a) / 3 := min_le_right _ _
      set J : Set ℝ := Set.Icc (a + η) (b - η)
      have hJsub : J ⊆ Set.Ioo a b := fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have hJdisj : Disjoint J (⋂ K : c, K.1) := by
        rw [Set.disjoint_left]
        intro t htJ htK
        have ht0 : t ∈ ⋂₀ c := Set.mem_sInter.mpr fun s hs => Set.mem_iInter.mp htK ⟨s, hs⟩
        have hmem : t ∈ Set.Ioo a b ∩ ⋂₀ c := ⟨hJsub htJ, ht0⟩
        rw [hemp] at hmem
        exact hmem
      obtain ⟨u, hu⟩ := isCompact_Icc.elim_finite_subfamily_closed (fun K : c => K.1)
        (fun K => (hcS K.2).1) hJdisj
      have hexK : ∃ K : Set ℝ, K ∈ c ∧ Disjoint J K := by
        by_cases hu_empty : u = ∅
        · exfalso
          have hmid : a + η ∈ J := ⟨le_rfl, by linarith⟩
          have : a + η ∈ ⋂ K ∈ u, K.1 := by simp [hu_empty]
          exact Set.disjoint_left.mp hu hmid this
        · have hun : u.Nonempty := Finset.nonempty_iff_ne_empty.mpr hu_empty
          have hmin_any : ∀ v : Finset c, v.Nonempty → ∃ K ∈ v, ∀ K' ∈ v, K.1 ⊆ K'.1 := by
            intro v hv
            induction hv using Finset.Nonempty.cons_induction with
            | singleton x => exact ⟨x, Finset.mem_singleton_self x, fun _ hy => by
                rw [Finset.mem_singleton.mp hy]⟩
            | cons x s hxs hs ih =>
              rcases ih with ⟨m, hms, hmsub⟩
              rcases hchain.total x.2 m.2 with hxm | hmx
              · refine ⟨x, Finset.mem_cons_self x s, fun y hy => ?_⟩
                rcases Finset.mem_cons.mp hy with rfl | hys
                · exact Subset.rfl
                · exact hxm.trans (hmsub y hys)
              · refine ⟨m, Finset.mem_cons_of_mem hms, fun y hy => ?_⟩
                rcases Finset.mem_cons.mp hy with rfl | hys
                · exact hmx
                · exact hmsub y hys
          rcases hmin_any u hun with ⟨K, hKu, hKsub⟩
          refine ⟨K.1, K.2, Set.disjoint_left.mpr fun t htJ htK => ?_⟩
          refine Set.disjoint_left.mp hu htJ ?_
          simp only [Set.mem_iInter]
          intro K' hK'u
          exact hKsub K' hK'u htK
      rcases hexK with ⟨K, hKc, hJK⟩
      have hKV := hcS hKc
      have haK : a ∈ K := Set.mem_sInter.mp ha K hKc
      have hbK : b ∈ K := Set.mem_sInter.mp hb K hKc
      set Sa : Set ℝ := K ∩ Set.Icc a (a + η)
      set Sb : Set ℝ := K ∩ Set.Icc (b - η) b
      have hSa_ne : Sa.Nonempty := ⟨a, haK, le_rfl, by linarith⟩
      have hSb_ne : Sb.Nonempty := ⟨b, hbK, by linarith, le_rfl⟩
      have hSa_bdd : BddAbove Sa := ⟨a + η, fun t ht => ht.2.2⟩
      have hSb_bdd : BddBelow Sb := ⟨b - η, fun t ht => ht.2.1⟩
      have hSa_cl : IsClosed Sa := hKV.1.inter isClosed_Icc
      have hSb_cl : IsClosed Sb := hKV.1.inter isClosed_Icc
      set a' : ℝ := sSup Sa
      set b' : ℝ := sInf Sb
      have ha'_mem : a' ∈ Sa := hSa_cl.csSup_mem hSa_ne hSa_bdd
      have hb'_mem : b' ∈ Sb := hSb_cl.csInf_mem hSb_ne hSb_bdd
      have hab' : a' < b' := by linarith [ha'_mem.2.2, hb'_mem.2.1]
      have hgap' : Set.Ioo a' b' ∩ K = ∅ := by
        ext t
        simp only [Set.mem_inter_iff, Set.mem_Ioo, Set.mem_empty_iff_false, iff_false, not_and]
        rintro ⟨ha't, htb'⟩ htK
        by_cases h1 : t ≤ a + η
        · have htSa : t ∈ Sa := ⟨htK, le_trans ha'_mem.2.1 ha't.le, h1⟩
          exact not_lt_of_ge (le_csSup hSa_bdd htSa) ha't
        · by_cases h2 : b - η ≤ t
          · have htSb : t ∈ Sb := ⟨htK, h2, le_trans htb'.le hb'_mem.2.2⟩
            exact not_lt_of_ge (csInf_le hSb_bdd htSb) htb'
          · exact Set.disjoint_left.mp hJK ⟨le_of_not_ge h1, le_of_not_ge h2⟩ htK
      have heqγ : γ a' = γ b' := hKV.2.2.2.2 a' ha'_mem.1 b' hb'_mem.1 hab' hgap'
      have hda : dist (γ a') (γ a) < ε / 2 := by
        refine hδ₁_spec a' (hKV.2.1 ha'_mem.1) ?_
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ha'_mem.2.1)]
        linarith [ha'_mem.2.2]
      have hdb : dist (γ b') (γ b) < ε / 2 := by
        refine hδ₂_spec b' (hKV.2.1 hb'_mem.1) ?_
        rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hb'_mem.2.2)]
        linarith [hb'_mem.2.1]
      calc dist (γ a) (γ b) ≤ dist (γ a) (γ a') + dist (γ a') (γ b) := dist_triangle _ _ _
        _ = dist (γ a') (γ a) + dist (γ b') (γ b) := by rw [dist_comm (γ a), heqγ]
        _ < ε / 2 + ε / 2 := add_lt_add hda hdb
        _ = ε := add_halves ε)
    I_unit (validClosed_I_unit γ)
  exact ⟨K, hmin⟩

/-- Injective arc extraction: any continuous path in `ℂ` on `[0, 1]` with `γ 0 ≠ γ 1` contains an
    injective continuous arc with the same endpoints and image inside `γ '' [0, 1]`. -/
lemma exists_inj_arc_of_path {γ : ℝ → ℂ} (hγ : ContinuousOn γ I_unit) (hne : γ 0 ≠ γ 1) :
    ∃ η : ℝ → ℂ, ContinuousOn η I_unit ∧ Set.InjOn η I_unit ∧
      η '' I_unit ⊆ γ '' I_unit ∧ η 0 = γ 0 ∧ η 1 = γ 1 := by
  obtain ⟨K, hKmin⟩ := exists_minimal_validClosed hγ
  have hKV : ValidClosed γ K := hKmin.prop
  have hKcl : IsClosed K := hKV.1
  have hKI : K ⊆ I_unit := hKV.2.1
  have h0K : (0 : ℝ) ∈ K := hKV.2.2.1
  have h1K : (1 : ℝ) ∈ K := hKV.2.2.2.1
  have hKgap : ∀ a ∈ K, ∀ b ∈ K, a < b → Set.Ioo a b ∩ K = ∅ → γ a = γ b := hKV.2.2.2.2
  have hmin_iff : ∀ a ∈ K, ∀ b ∈ K, a < b → (γ a = γ b ↔ Set.Ioo a b ∩ K = ∅) := by
    intro a ha b hb hab
    refine ⟨fun heq => ?_, hKgap a ha b hb hab⟩
    by_contra hne_gap
    have hpos : (Set.Ioo a b ∩ K).Nonempty := Set.nonempty_iff_ne_empty.mpr hne_gap
    set K' : Set ℝ := K \ Set.Ioo a b
    have hK'sub : K' ⊆ K := Set.sdiff_subset
    have hK'V : ValidClosed γ K' := by
      refine ⟨hKcl.sdiff isOpen_Ioo, hK'sub.trans hKI,
        ⟨h0K, fun h0 => not_lt_of_ge (hKI ha).1 h0.1⟩,
        ⟨h1K, fun h1 => not_lt_of_ge (hKI hb).2 h1.2⟩, ?_⟩
      intro u hu v hv huv huv_gap
      have huK : u ∈ K := hu.1
      have hvK : v ∈ K := hv.1
      by_cases h1 : v ≤ a
      · refine hKgap u huK v hvK huv ?_
        ext t
        simp only [Set.mem_inter_iff, Set.mem_Ioo, Set.mem_empty_iff_false, iff_false, not_and]
        intro ht htK
        have ht' : t ∈ Set.Ioo u v ∩ K' := ⟨ht, htK, fun h => not_lt_of_ge h1 (lt_trans h.1 ht.2)⟩
        rw [huv_gap] at ht'; exact ht'
      · by_cases h2 : b ≤ u
        · refine hKgap u huK v hvK huv ?_
          ext t
          simp only [Set.mem_inter_iff, Set.mem_Ioo, Set.mem_empty_iff_false, iff_false, not_and]
          intro ht htK
          have ht' : t ∈ Set.Ioo u v ∩ K' := ⟨ht, htK, fun h => not_lt_of_ge h2 (lt_trans ht.1 h.2)⟩
          rw [huv_gap] at ht'; exact ht'
        · have hua : u ≤ a := by
            by_contra hgt
            exact hu.2 ⟨lt_of_not_ge hgt, lt_of_not_ge h2⟩
          have hbv : b ≤ v := by
            by_contra hlt
            exact hv.2 ⟨lt_of_not_ge h1, lt_of_not_ge hlt⟩
          have hγua : γ u = γ a := by
            rcases eq_or_lt_of_le hua with rfl | hlt
            · rfl
            · refine hKgap u huK a ha hlt ?_
              ext t
              simp only [Set.mem_inter_iff, Set.mem_Ioo, Set.mem_empty_iff_false, iff_false, not_and]
              intro ht htK
              have ht' : t ∈ Set.Ioo u v ∩ K' :=
                ⟨⟨ht.1, lt_of_lt_of_le ht.2 (hab.le.trans hbv)⟩, htK, fun h => not_lt_of_ge ht.2.le h.1⟩
              rw [huv_gap] at ht'; exact ht'
          have hγbv : γ b = γ v := by
            rcases eq_or_lt_of_le hbv with rfl | hlt
            · rfl
            · refine hKgap b hb v hvK hlt ?_
              ext t
              simp only [Set.mem_inter_iff, Set.mem_Ioo, Set.mem_empty_iff_false, iff_false, not_and]
              intro ht htK
              have ht' : t ∈ Set.Ioo u v ∩ K' :=
                ⟨⟨lt_of_le_of_lt (hua.trans hab.le) ht.1, ht.2⟩, htK, fun h => not_lt_of_ge ht.1.le h.2⟩
              rw [huv_gap] at ht'; exact ht'
          exact hγua.trans (heq.trans hγbv)
    have hKsubK' : K ⊆ K' := hKmin.le_of_le hK'V hK'sub
    rcases hpos with ⟨w, hwIoo, hwK⟩
    exact (hKsubK' hwK).2 hwIoo
  -- Left representatives `L` of `γ`-fibers in `K`
  set L : Set ℝ := {x ∈ K | ∀ y ∈ K, γ y = γ x → x ≤ y}
  have hL_sub_K : L ⊆ K := fun _ hx => hx.1
  have hL_inj : Set.InjOn γ L := by
    intro x hx y hy hxy
    exact le_antisymm (hx.2 y hy.1 hxy.symm) (hy.2 x hx.1 hxy)
  have hrep : ∀ y ∈ K, ∃ x ∈ L, x ≤ y ∧ γ x = γ y ∧ (x < y → Set.Ioo x y ∩ K = ∅) := by
    intro y hy
    by_cases hyL : y ∈ L
    · exact ⟨y, hyL, le_rfl, rfl, fun h => (lt_irrefl y h).elim⟩
    · simp only [L, Set.mem_ofPred_eq, not_and, not_forall, not_le] at hyL
      rcases hyL hy with ⟨x, hxK, hγxy, hxy⟩
      refine ⟨x, ⟨hxK, fun z hzK hγzx => ?_⟩, hxy.le, hγxy, fun _ => (hmin_iff x hxK y hy hxy).mp hγxy⟩
      by_contra hlt
      have hzx : z < x := lt_of_not_ge hlt
      have hgap := (hmin_iff z hzK y hy (lt_trans hzx hxy)).mp (hγzx.trans hγxy)
      have hxmem : x ∈ Set.Ioo z y ∩ K := ⟨⟨hzx, hxy⟩, hxK⟩
      rw [hgap] at hxmem; exact hxmem
  have h0L : (0 : ℝ) ∈ L := ⟨h0K, fun y hy _ => (hKI hy).1⟩
  obtain ⟨m₁, hm₁L, hm₁_le1, hγm₁, hm₁_gap⟩ := hrep 1 h1K
  have hm₁_max : ∀ x ∈ L, x ≤ m₁ := by
    intro x hxL
    by_contra hlt
    have hm₁x : m₁ < x := lt_of_not_ge hlt
    have hx1 : x ≤ 1 := (hKI hxL.1).2
    have hm₁1 : m₁ < 1 := lt_of_lt_of_le hm₁x hx1
    rcases eq_or_lt_of_le hx1 with rfl | hx_lt1
    · exact not_lt_of_ge (hxL.2 m₁ hm₁L.1 hγm₁) hm₁1
    · have hxmem : x ∈ Set.Ioo m₁ 1 ∩ K := ⟨⟨hm₁x, hx_lt1⟩, hxL.1⟩
      rw [hm₁_gap hm₁1] at hxmem; exact hxmem
  have hm0_lt_m1 : (0 : ℝ) < m₁ := by
    refine lt_of_le_of_ne (hKI hm₁L.1).1 ?_
    intro h0eq
    exact hne (by rw [h0eq, hγm₁])
  have hL_dense : ∀ x ∈ L, ∀ y ∈ L, x < y → ∃ z ∈ L, x < z ∧ z < y := by
    intro x hxL y hyL hxy
    have hne_xy : γ x ≠ γ y := fun heq => ne_of_lt hxy (hL_inj hxL hyL heq)
    have hgap_ne : (Set.Ioo x y ∩ K).Nonempty := by
      rw [Set.nonempty_iff_ne_empty]
      intro hemp
      exact hne_xy ((hmin_iff x hxL.1 y hyL.1 hxy).mpr hemp)
    rcases hgap_ne with ⟨w, hwIoo, hwK⟩
    by_cases hwL : w ∈ L
    · exact ⟨w, hwL, hwIoo.1, hwIoo.2⟩
    · obtain ⟨a, haL, haw, hγaw, hagap⟩ := hrep w hwK
      have haw_lt : a < w := lt_of_le_of_ne haw (fun heq => hwL (heq ▸ haL))
      have hxa : x ≤ a := by
        by_contra hlt
        have hax : a < x := lt_of_not_ge hlt
        have hxmem : x ∈ Set.Ioo a w ∩ K := ⟨⟨hax, hwIoo.1⟩, hxL.1⟩
        rw [hagap haw_lt] at hxmem; exact hxmem
      rcases lt_or_eq_of_le hxa with hxa_lt | rfl
      · exact ⟨a, haL, hxa_lt, lt_trans haw_lt hwIoo.2⟩
      · have hne_wy : γ w ≠ γ y := by rw [← hγaw]; exact hne_xy
        have hgap2 : (Set.Ioo w y ∩ K).Nonempty := by
          rw [Set.nonempty_iff_ne_empty]
          intro hemp
          exact hne_wy ((hmin_iff w hwK y hyL.1 hwIoo.2).mpr hemp)
        rcases hgap2 with ⟨w', hw'Ioo, hw'K⟩
        obtain ⟨a', ha'L, ha'w', _, ha'gap⟩ := hrep w' hw'K
        have hwa' : w ≤ a' := by
          by_contra hlt
          have ha'w : a' < w := lt_of_not_ge hlt
          have hwmem : w ∈ Set.Ioo a' w' ∩ K := ⟨⟨ha'w, hw'Ioo.1⟩, hwK⟩
          rw [ha'gap (lt_trans ha'w hw'Ioo.1)] at hwmem; exact hwmem
        exact ⟨a', ha'L, lt_of_lt_of_le hwIoo.1 hwa', lt_of_le_of_lt ha'w' hw'Ioo.2⟩
  have hL_csSup : ∀ S : Set ℝ, S.Nonempty → S ⊆ L → sSup S ∈ L := by
    intro S hSne hSL
    have hSK : S ⊆ K := hSL.trans hL_sub_K
    have hSbdd : BddAbove S := ⟨1, fun t ht => (hKI (hSK ht)).2⟩
    have hsK : sSup S ∈ K := hKcl.closure_subset_iff.mpr hSK (csSup_mem_closure hSne hSbdd)
    refine ⟨hsK, fun y hyK hγys => ?_⟩
    by_contra hlt
    have hys : y < sSup S := lt_of_not_ge hlt
    have hgap := (hmin_iff y hyK (sSup S) hsK hys).mp hγys
    have hub : ∀ t ∈ S, t ≤ y := by
      intro t ht
      have hts : t ≤ sSup S := le_csSup hSbdd ht
      have htne : t ≠ sSup S := by
        intro heq
        have htL := hSL ht
        rw [heq] at htL
        exact not_lt_of_ge (htL.2 y hyK hγys) hys
      have ht_lt : t < sSup S := lt_of_le_of_ne hts htne
      by_contra hgt
      have hyt : y < t := lt_of_not_ge hgt
      have htmem : t ∈ Set.Ioo y (sSup S) ∩ K := ⟨⟨hyt, ht_lt⟩, hSK ht⟩
      rw [hgap] at htmem; exact htmem
    exact not_lt_of_ge (csSup_le hSne hub) hys
  -- Countable order-dense subset `D` of `L_open`
  set L_open : Set ℝ := {x ∈ L | (0 : ℝ) < x ∧ x < m₁}
  let pick : ℚ × ℚ → Set ℝ := fun pq =>
    if h : (Set.Ioo (pq.1 : ℝ) (pq.2 : ℝ) ∩ L_open).Nonempty then {h.choose} else ∅
  set D : Set ℝ := ⋃ pq : ℚ × ℚ, pick pq
  have hD_sub_Lo : D ⊆ L_open := by
    intro d hd
    rcases Set.mem_iUnion.mp hd with ⟨pq, hpq⟩
    simp only [pick] at hpq
    split_ifs at hpq with hne_pq
    · rw [Set.mem_singleton_iff.mp hpq]
      exact hne_pq.choose_spec.2
    · exact hpq.elim
  have hD_sub_L : D ⊆ L := fun d hd => (hD_sub_Lo hd).1
  have hD_cnt : D.Countable := by
    refine Set.countable_iUnion fun pq => ?_
    simp only [pick]
    split_ifs
    · exact Set.countable_singleton _
    · exact Set.countable_empty
  have hD_dense : ∀ x ∈ L, ∀ y ∈ L, x < y → ∃ d ∈ D, x < d ∧ d < y := by
    intro x hxL y hyL hxy
    obtain ⟨z, hzL, hxz, hzy⟩ := hL_dense x hxL y hyL hxy
    have hzLo : z ∈ L_open := ⟨hzL, lt_of_le_of_lt (hKI hxL.1).1 hxz,
      lt_of_lt_of_le hzy (hm₁_max y hyL)⟩
    obtain ⟨p, hxp, hpz⟩ := exists_rat_btwn hxz
    obtain ⟨q, hzq, hqy⟩ := exists_rat_btwn hzy
    have hne_pq : (Set.Ioo (p : ℝ) (q : ℝ) ∩ L_open).Nonempty := ⟨z, ⟨hpz, hzq⟩, hzLo⟩
    refine ⟨hne_pq.choose, ?_, lt_trans hxp hne_pq.choose_spec.1.1,
      lt_trans hne_pq.choose_spec.1.2 hqy⟩
    refine Set.mem_iUnion.mpr ⟨(p, q), ?_⟩
    simp [pick, hne_pq]
  -- Cantor isomorphism `Q01 ≃o D`
  let Q01 := {q : ℚ // (0 : ℚ) < q ∧ q < 1}
  let Dsub := {x : ℝ // x ∈ D}
  have : Countable Q01 := inferInstance
  have : Countable Dsub := hD_cnt.to_subtype
  have : Nonempty Q01 := ⟨⟨1 / 2, by norm_num, by norm_num⟩⟩
  have : Nonempty Dsub := by
    obtain ⟨d, hd, _, _⟩ := hD_dense 0 h0L m₁ hm₁L hm0_lt_m1
    exact ⟨⟨d, hd⟩⟩
  have : DenselyOrdered Q01 := ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ hab => by
    have hab' : a < b := hab
    refine ⟨⟨(a + b) / 2, by linarith [ha.1, hb.1], by linarith [ha.2, hb.2]⟩, ?_, ?_⟩
    · change a < (a + b) / 2; linarith
    · change (a + b) / 2 < b; linarith⟩
  have : NoMinOrder Q01 := ⟨fun ⟨a, ha⟩ =>
    ⟨⟨a / 2, by linarith [ha.1], by linarith [ha.1, ha.2]⟩, by change a / 2 < a; linarith [ha.1]⟩⟩
  have : NoMaxOrder Q01 := ⟨fun ⟨a, ha⟩ =>
    ⟨⟨(a + 1) / 2, by linarith [ha.1], by linarith [ha.2]⟩, by change a < (a + 1) / 2; linarith [ha.2]⟩⟩
  have : DenselyOrdered Dsub := ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ hab => by
    obtain ⟨d, hd, had, hdb⟩ := hD_dense a (hD_sub_L ha) b (hD_sub_L hb) hab
    exact ⟨⟨d, hd⟩, had, hdb⟩⟩
  have : NoMinOrder Dsub := ⟨fun ⟨a, ha⟩ => by
    obtain ⟨d, hd, _, hda⟩ := hD_dense 0 h0L a (hD_sub_L ha) (hD_sub_Lo ha).2.1
    exact ⟨⟨d, hd⟩, hda⟩⟩
  have : NoMaxOrder Dsub := ⟨fun ⟨a, ha⟩ => by
    obtain ⟨d, hd, had, _⟩ := hD_dense a (hD_sub_L ha) m₁ hm₁L (hD_sub_Lo ha).2.2
    exact ⟨⟨d, hd⟩, had⟩⟩
  obtain ⟨e⟩ := Order.iso_of_countable_dense (α := Q01) (β := Dsub)
  -- Order-preserving map `ψ : [0, 1] → L`
  let S_of (t : ℝ) : Set ℝ := insert (0 : ℝ) {x : ℝ | ∃ q : Q01, (q.1 : ℝ) ≤ t ∧ (e q).1 = x}
  let ψ (t : ℝ) : ℝ := sSup (S_of t)
  have hS_ne : ∀ t : ℝ, (S_of t).Nonempty := fun t => ⟨0, Or.inl rfl⟩
  have hS_sub_L : ∀ t : ℝ, S_of t ⊆ L := by
    intro t x hx
    rcases hx with rfl | ⟨q, _, rfl⟩
    · exact h0L
    · exact hD_sub_L (e q).2
  have hS_bdd : ∀ t : ℝ, BddAbove (S_of t) := fun t => ⟨m₁, fun x hx => hm₁_max x (hS_sub_L t hx)⟩
  have hψ_mem_L : ∀ t : ℝ, ψ t ∈ L := fun t => hL_csSup (S_of t) (hS_ne t) (hS_sub_L t)
  have hψ_mem_I : ∀ t : ℝ, ψ t ∈ I_unit := fun t => hKI (hψ_mem_L t).1
  have hψ_zero : ψ 0 = 0 := by
    apply le_antisymm
    · refine csSup_le (hS_ne 0) ?_
      rintro x (rfl | ⟨q, hq0, rfl⟩)
      · exact le_rfl
      · exfalso
        have hqpos : (0 : ℝ) < (q.1 : ℝ) := by exact_mod_cast q.2.1
        linarith
    · exact le_csSup (hS_bdd 0) (Or.inl rfl)
  have hψ_one : ψ 1 = m₁ := by
    apply le_antisymm
    · exact hm₁_max (ψ 1) (hψ_mem_L 1)
    · by_contra hlt
      have h1lt : ψ 1 < m₁ := lt_of_not_ge hlt
      obtain ⟨d, hd, hψd, _⟩ := hD_dense (ψ 1) (hψ_mem_L 1) m₁ hm₁L h1lt
      set q : Q01 := e.symm ⟨d, hd⟩
      have hq1 : (q.1 : ℝ) ≤ 1 := by exact_mod_cast q.2.2.le
      have hd_mem : d ∈ S_of 1 := Or.inr ⟨q, hq1, by simp [q]⟩
      exact not_lt_of_ge (le_csSup (hS_bdd 1) hd_mem) hψd
  have hψ_strictMono : StrictMonoOn ψ I_unit := by
    intro s hs t ht hst
    obtain ⟨q₁, hsq₁, hq₁t⟩ := exists_rat_btwn hst
    obtain ⟨q₂, hq₁q₂, hq₂t⟩ := exists_rat_btwn hq₁t
    have hq₁_01 : (0 : ℚ) < q₁ ∧ q₁ < 1 := by
      have h0 : (0 : ℝ) < (q₁ : ℝ) := by linarith [hs.1]
      have h1 : (q₁ : ℝ) < 1 := by linarith [ht.2]
      exact ⟨by exact_mod_cast h0, by exact_mod_cast h1⟩
    have hq₂_01 : (0 : ℚ) < q₂ ∧ q₂ < 1 := by
      have h0 : (0 : ℝ) < (q₂ : ℝ) := by linarith [hs.1]
      have h1 : (q₂ : ℝ) < 1 := by linarith [ht.2]
      exact ⟨by exact_mod_cast h0, by exact_mod_cast h1⟩
    let Q₁ : Q01 := ⟨q₁, hq₁_01⟩
    let Q₂ : Q01 := ⟨q₂, hq₂_01⟩
    have hQ₁₂ : Q₁ < Q₂ := by
      change q₁ < q₂
      exact_mod_cast hq₁q₂
    have he₁₂ : (e Q₁).1 < (e Q₂).1 := e.strictMono hQ₁₂
    have hψs_le : ψ s ≤ (e Q₁).1 := by
      refine csSup_le (hS_ne s) ?_
      rintro x (rfl | ⟨q, hqs, rfl⟩)
      · exact (hD_sub_Lo (e Q₁).2).2.1.le
      · have hqQ₁ : q < Q₁ := by
          change q.1 < q₁
          exact_mod_cast (lt_of_le_of_lt hqs hsq₁)
        exact (e.strictMono hqQ₁).le
    have hle_ψt : (e Q₂).1 ≤ ψ t :=
      le_csSup (hS_bdd t) (Or.inr ⟨Q₂, hq₂t.le, rfl⟩)
    exact lt_of_le_of_lt hψs_le (lt_of_lt_of_le he₁₂ hle_ψt)
  -- Left limit of `ψ` at `t₀ ∈ (0, 1]` equals `ψ t₀`
  have hψ_left_lim : ∀ t₀ ∈ I_unit, (0 : ℝ) < t₀ → ∀ δ > 0,
      ∃ δL > 0, ∀ t ∈ I_unit, t ≤ t₀ → t₀ - t < δL → ψ t₀ - ψ t < δ := by
    intro t₀ ht₀ ht₀_pos δ hδ
    have hsup : sSup (ψ '' Set.Ico 0 t₀) = ψ t₀ := by
      have hne_l : (ψ '' Set.Ico 0 t₀).Nonempty := ⟨ψ 0, 0, ⟨le_rfl, ht₀_pos⟩, rfl⟩
      have hsub_l : ψ '' Set.Ico 0 t₀ ⊆ L := by rintro _ ⟨t, _, rfl⟩; exact hψ_mem_L t
      have hbdd_l : BddAbove (ψ '' Set.Ico 0 t₀) := ⟨ψ t₀, by
        rintro _ ⟨t, ht, rfl⟩
        exact (hψ_strictMono ⟨ht.1, ht.2.le.trans ht₀.2⟩ ht₀ ht.2).le⟩
      set a' := sSup (ψ '' Set.Ico 0 t₀)
      have ha'L : a' ∈ L := hL_csSup _ hne_l hsub_l
      refine le_antisymm (csSup_le hne_l fun _ ⟨t, ht, htx⟩ =>
        htx ▸ (hψ_strictMono ⟨ht.1, ht.2.le.trans ht₀.2⟩ ht₀ ht.2).le) ?_
      by_contra hlt
      have ha'_lt : a' < ψ t₀ := lt_of_not_ge hlt
      obtain ⟨d₁, hd₁, ha'd₁, hd₁ψ⟩ := hD_dense a' ha'L (ψ t₀) (hψ_mem_L t₀) ha'_lt
      obtain ⟨d₂, hd₂, hd₁d₂, hd₂ψ⟩ := hD_dense d₁ (hD_sub_L hd₁) (ψ t₀) (hψ_mem_L t₀) hd₁ψ
      set q₁ : Q01 := e.symm ⟨d₁, hd₁⟩
      set q₂ : Q01 := e.symm ⟨d₂, hd₂⟩
      have hq₁q₂ : q₁ < q₂ := by
        have hlt_e : e q₁ < e q₂ := by
          change (e q₁).1 < (e q₂).1
          simpa [q₁, q₂] using hd₁d₂
        exact e.strictMono.lt_iff_lt.mp hlt_e
      rcases lt_or_ge (q₁.1 : ℝ) t₀ with hq₁_lt | ht₀_le
      · let t : ℝ := ((q₁.1 : ℝ) + t₀) / 2
        have hq₁_pos : (0 : ℝ) < (q₁.1 : ℝ) := by exact_mod_cast q₁.2.1
        have ht_mem : t ∈ Set.Ico 0 t₀ := ⟨by dsimp [t]; linarith, by dsimp [t]; linarith⟩
        have hd₁_le : d₁ ≤ ψ t :=
          le_csSup (hS_bdd t) (Or.inr ⟨q₁, by dsimp [t]; linarith, by simp [q₁]⟩)
        have hψt_le : ψ t ≤ a' := le_csSup hbdd_l ⟨t, ht_mem, rfl⟩
        linarith
      · have hψt₀_le : ψ t₀ ≤ d₂ := by
          refine csSup_le (hS_ne t₀) ?_
          rintro x (rfl | ⟨q, hqt₀, rfl⟩)
          · exact (hD_sub_Lo hd₂).2.1.le
          · have hq_lt : q < q₂ := by
              have hq_le1 : q ≤ q₁ := by
                change q.1 ≤ q₁.1
                exact_mod_cast (hqt₀.trans ht₀_le)
              exact lt_of_le_of_lt hq_le1 hq₁q₂
            have : (e q).1 < (e q₂).1 := e.strictMono hq_lt
            simpa [q₂] using this.le
        linarith
    have hlt_sup : ψ t₀ - δ < sSup (ψ '' Set.Ico 0 t₀) := by linarith
    have hne_l : (ψ '' Set.Ico 0 t₀).Nonempty := ⟨ψ 0, 0, ⟨le_rfl, ht₀_pos⟩, rfl⟩
    obtain ⟨_, ⟨t₁, ht₁, rfl⟩, ht₁_gt⟩ := exists_lt_of_lt_csSup hne_l hlt_sup
    refine ⟨t₀ - t₁, by linarith [ht₁.2], fun t ht htt₀ hdiff => ?_⟩
    have ht₁t : t₁ < t := by linarith
    have hψt₁_le : ψ t₁ ≤ ψ t := (hψ_strictMono ⟨ht₁.1, ht₁.2.le.trans ht₀.2⟩ ht ht₁t).le
    linarith
  -- Right limit `b` of `ψ` at `t₀ ∈ [0, 1)` satisfies `b ∈ K` and `γ b = γ (ψ t₀)`
  have hψ_right_lim : ∀ t₀ ∈ I_unit, t₀ < (1 : ℝ) →
      ∃ b ∈ K, ψ t₀ ≤ b ∧ γ b = γ (ψ t₀) ∧
        (∀ t ∈ I_unit, t₀ < t → b ≤ ψ t) ∧
        ∀ δ > 0, ∃ δR > 0, ∀ t ∈ I_unit, t₀ < t → t - t₀ < δR → ψ t - b < δ := by
    intro t₀ ht₀ ht₀_lt1
    have hne_r : (ψ '' Set.Ioc t₀ 1).Nonempty := ⟨ψ 1, 1, ⟨ht₀_lt1, le_rfl⟩, rfl⟩
    have hbdd_r : BddBelow (ψ '' Set.Ioc t₀ 1) := ⟨ψ t₀, by
      rintro _ ⟨t, ht, rfl⟩
      exact (hψ_strictMono ht₀ ⟨ht₀.1.trans ht.1.le, ht.2⟩ ht.1).le⟩
    set b : ℝ := sInf (ψ '' Set.Ioc t₀ 1)
    have hb_ge : ψ t₀ ≤ b := le_csInf hne_r fun _ ⟨t, ht, htx⟩ =>
      htx ▸ (hψ_strictMono ht₀ ⟨ht₀.1.trans ht.1.le, ht.2⟩ ht.1).le
    have hbK : b ∈ K := by
      have hsubK : ψ '' Set.Ioc t₀ 1 ⊆ K := by rintro _ ⟨t, _, rfl⟩; exact (hψ_mem_L t).1
      have hmem_cl : b ∈ closure (ψ '' Set.Ioc t₀ 1) := csInf_mem_closure hne_r hbdd_r
      exact hKcl.closure_subset_iff.mpr hsubK hmem_cl
    have hγb : γ b = γ (ψ t₀) := by
      rcases eq_or_lt_of_le hb_ge with heq | hab
      · rw [heq]
      · refine (hKgap (ψ t₀) (hψ_mem_L t₀).1 b hbK hab ?_).symm
        ext w
        simp only [Set.mem_inter_iff, Set.mem_Ioo, Set.mem_empty_iff_false, iff_false, not_and]
        intro hwIoo hwK
        have hexz : ∃ z ∈ L, ψ t₀ < z ∧ z < b := by
          by_cases hwL : w ∈ L
          · exact ⟨w, hwL, hwIoo.1, hwIoo.2⟩
          · obtain ⟨a, haL, haw, hγaw, hagap⟩ := hrep w hwK
            have haw_lt : a < w := lt_of_le_of_ne haw (fun heq => hwL (heq ▸ haL))
            have hψa : ψ t₀ ≤ a := by
              by_contra hlt
              have haψ : a < ψ t₀ := lt_of_not_ge hlt
              have hmem : ψ t₀ ∈ Set.Ioo a w ∩ K := ⟨⟨haψ, hwIoo.1⟩, (hψ_mem_L t₀).1⟩
              rw [hagap haw_lt] at hmem; exact hmem
            rcases lt_or_eq_of_le hψa with hlt | hEq
            · exact ⟨a, haL, hlt, lt_trans haw_lt hwIoo.2⟩
            · have hgap2 : (Set.Ioo w b ∩ K).Nonempty := by
                rw [Set.nonempty_iff_ne_empty]
                intro hemp
                have hγwb : γ w = γ b := hKgap w hwK b hbK hwIoo.2 hemp
                have hγψb : γ (ψ t₀) = γ b := by rw [hEq, hγaw, hγwb]
                have hbig := (hmin_iff (ψ t₀) (hψ_mem_L t₀).1 b hbK hab).mp hγψb
                have hwmem : w ∈ Set.Ioo (ψ t₀) b ∩ K := ⟨hwIoo, hwK⟩
                rw [hbig] at hwmem; exact hwmem
              rcases hgap2 with ⟨w', hw'Ioo, hw'K⟩
              obtain ⟨a', ha'L, ha'w', _, ha'gap⟩ := hrep w' hw'K
              have hwa' : w ≤ a' := by
                by_contra hlt
                have ha'w : a' < w := lt_of_not_ge hlt
                have hwmem : w ∈ Set.Ioo a' w' ∩ K := ⟨⟨ha'w, hw'Ioo.1⟩, hwK⟩
                rw [ha'gap (lt_trans ha'w hw'Ioo.1)] at hwmem; exact hwmem
              exact ⟨a', ha'L, lt_of_lt_of_le hwIoo.1 hwa', lt_of_le_of_lt ha'w' hw'Ioo.2⟩
        rcases hexz with ⟨z, hzL, hψz, hzb⟩
        obtain ⟨d₁, hd₁, hψd₁, hd₁z⟩ := hD_dense (ψ t₀) (hψ_mem_L t₀) z hzL hψz
        obtain ⟨d₂, hd₂, hd₁d₂, hd₂z⟩ := hD_dense d₁ (hD_sub_L hd₁) z hzL hd₁z
        set q₁ : Q01 := e.symm ⟨d₁, hd₁⟩
        set q₂ : Q01 := e.symm ⟨d₂, hd₂⟩
        have hq₁q₂ : q₁ < q₂ := by
          have hlt_e : e q₁ < e q₂ := by
            change (e q₁).1 < (e q₂).1
            simpa [q₁, q₂] using hd₁d₂
          exact e.strictMono.lt_iff_lt.mp hlt_e
        have ht₀_lt_q₁ : t₀ < (q₁.1 : ℝ) := by
          by_contra hle
          have hd₁_le : d₁ ≤ ψ t₀ :=
            le_csSup (hS_bdd t₀) (Or.inr ⟨q₁, le_of_not_gt hle, by simp [q₁]⟩)
          linarith
        have hq₁_lt1 : (q₁.1 : ℝ) < 1 := by exact_mod_cast q₁.2.2
        have hψq₁_le : ψ (q₁.1 : ℝ) ≤ d₂ := by
          refine csSup_le (hS_ne (q₁.1 : ℝ)) ?_
          rintro x (rfl | ⟨q, hqq₁, rfl⟩)
          · exact (hD_sub_Lo hd₂).2.1.le
          · have hq_lt : q < q₂ := lt_of_le_of_lt (by exact_mod_cast hqq₁) hq₁q₂
            have : (e q).1 < (e q₂).1 := e.strictMono hq_lt
            simpa [q₂] using this.le
        have hb_le : b ≤ ψ (q₁.1 : ℝ) := csInf_le hbdd_r ⟨(q₁.1 : ℝ), ⟨ht₀_lt_q₁, hq₁_lt1.le⟩, rfl⟩
        linarith
    refine ⟨b, hbK, hb_ge, hγb,
      fun t ht ht₀t => csInf_le hbdd_r ⟨t, ⟨ht₀t, ht.2⟩, rfl⟩,
      fun δ hδ => ?_⟩
    have hgt_inf : sInf (ψ '' Set.Ioc t₀ 1) < b + δ := by linarith
    obtain ⟨_, ⟨t₁, ht₁, rfl⟩, ht₁_lt⟩ := exists_lt_of_csInf_lt hne_r hgt_inf
    refine ⟨t₁ - t₀, by linarith [ht₁.1], fun t ht ht₀t hdiff => ?_⟩
    have htt₁ : t < t₁ := by linarith
    have hψt_le : ψ t ≤ ψ t₁ := (hψ_strictMono ht ⟨ht₀.1.trans ht₁.1.le, ht₁.2⟩ htt₁).le
    linarith
  -- Assemble `η = γ ∘ ψ`
  refine ⟨γ ∘ ψ, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Metric.continuousOn_iff]
    intro t₀ ht₀ ε hε
    have haI : ψ t₀ ∈ I_unit := hψ_mem_I t₀
    obtain ⟨δa, hδa, hδa_spec⟩ := Metric.continuousOn_iff.mp hγ (ψ t₀) haI ε hε
    have hleft : ∃ δL > 0, ∀ t ∈ I_unit, t ≤ t₀ → t₀ - t < δL → dist (γ (ψ t)) (γ (ψ t₀)) < ε := by
      rcases eq_or_lt_of_le ht₀.1 with h0eq | ht₀_pos
      · refine ⟨1, zero_lt_one, fun t ht htt₀ _ => ?_⟩
        have hteq : t = t₀ := le_antisymm htt₀ (h0eq ▸ ht.1)
        simp [hteq, hε]
      · obtain ⟨δL, hδL, hL⟩ := hψ_left_lim t₀ ht₀ ht₀_pos δa hδa
        refine ⟨δL, hδL, fun t ht htt₀ hdiff => ?_⟩
        refine hδa_spec (ψ t) (hψ_mem_I t) ?_
        have hle : ψ t ≤ ψ t₀ := by
          rcases eq_or_lt_of_le htt₀ with rfl | hlt
          · exact le_rfl
          · exact (hψ_strictMono ht ht₀ hlt).le
        rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]
        exact hL t ht htt₀ hdiff
    have hright : ∃ δR > 0, ∀ t ∈ I_unit, t₀ < t → t - t₀ < δR → dist (γ (ψ t)) (γ (ψ t₀)) < ε := by
      rcases eq_or_lt_of_le ht₀.2 with h1eq | ht₀_lt1
      · refine ⟨1, zero_lt_one, fun t ht ht₀t _ => ?_⟩
        linarith [ht.2]
      · obtain ⟨b, hbK, _, hγb, hb_le_fn, hR⟩ := hψ_right_lim t₀ ht₀ ht₀_lt1
        obtain ⟨δb, hδb, hδb_spec⟩ := Metric.continuousOn_iff.mp hγ b (hKI hbK) ε hε
        obtain ⟨δR, hδR, hR'⟩ := hR δb hδb
        refine ⟨δR, hδR, fun t ht ht₀t hdiff => ?_⟩
        rw [← hγb]
        refine hδb_spec (ψ t) (hψ_mem_I t) ?_
        have hb_le : b ≤ ψ t := hb_le_fn t ht ht₀t
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hb_le)]
        exact hR' t ht ht₀t hdiff
    rcases hleft with ⟨δL, hδL, hL⟩
    rcases hright with ⟨δR, hδR, hR⟩
    refine ⟨min δL δR, lt_min hδL hδR, fun t ht hdist => ?_⟩
    rw [Real.dist_eq] at hdist
    rcases le_or_gt t t₀ with htt₀ | ht₀t
    · exact hL t ht htt₀ (by
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr htt₀)] at hdist
        exact lt_of_lt_of_le hdist (min_le_left _ _))
    · exact hR t ht ht₀t (by
        rw [abs_of_nonneg (sub_nonneg.mpr ht₀t.le)] at hdist
        exact lt_of_lt_of_le hdist (min_le_right _ _))
  · intro s hs t ht heq
    have hψeq : ψ s = ψ t := hL_inj (hψ_mem_L s) (hψ_mem_L t) heq
    exact hψ_strictMono.injOn hs ht hψeq
  · rintro _ ⟨t, _, rfl⟩
    exact ⟨ψ t, hψ_mem_I t, rfl⟩
  · simp [hψ_zero]
  · simp [hψ_one, hγm₁]

end

end Conjectures.BrownianBuriedPoints.FrozenTargets
