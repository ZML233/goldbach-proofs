import Conjectures.BrownianBuriedPoints.Avoidance.StripSep

namespace Conjectures.BrownianBuriedPoints.AvoidanceStrip

open Set Topology Metric MeasureTheory Real
open scoped Real

noncomputable section

/-! ### 1. Inner-end ordering (`yMin`, `yMax`) and monotonicity of `AboveStrip` / `BelowStrip` -/

/-- Minimum vertical coordinate where a crossing `K ⊆ [0, l] × ℝ` meets the left boundary `{0} × ℝ`. -/
def yMin (K : Set (ℝ × ℝ)) : ℝ := sInf {y : ℝ | (0, y) ∈ K}

/-- Maximum vertical coordinate where a crossing `K ⊆ [0, l] × ℝ` meets the left boundary `{0} × ℝ`. -/
def yMax (K : Set (ℝ × ℝ)) : ℝ := sSup {y : ℝ | (0, y) ∈ K}

lemma isCompact_leftSlice {K : Set (ℝ × ℝ)} (hK : IsCompact K) :
    IsCompact {y : ℝ | (0, y) ∈ K} := by
  have hclosed : IsClosed {y : ℝ | (0, y) ∈ K} :=
    hK.isClosed.preimage (continuous_const.prodMk continuous_id)
  have hbdd : Bornology.IsBounded {y : ℝ | (0, y) ∈ K} := by
    have hproj : IsCompact (Prod.snd '' K) := hK.image continuous_snd
    exact hproj.isBounded.subset fun y hy => ⟨(0, y), hy, rfl⟩
  exact Metric.isCompact_of_isClosed_isBounded hclosed hbdd

lemma yMin_mem {K : Set (ℝ × ℝ)} (hK : IsCompact K) (hL : ∃ y, (0, y) ∈ K) :
    (0, yMin K) ∈ K :=
  (isCompact_leftSlice hK).isClosed.csInf_mem hL (isCompact_leftSlice hK).bddBelow

lemma yMax_mem {K : Set (ℝ × ℝ)} (hK : IsCompact K) (hL : ∃ y, (0, y) ∈ K) :
    (0, yMax K) ∈ K :=
  (isCompact_leftSlice hK).isClosed.csSup_mem hL (isCompact_leftSlice hK).bddAbove

lemma yMin_le {K : Set (ℝ × ℝ)} (hK : IsCompact K) {y : ℝ} (hy : (0, y) ∈ K) :
    yMin K ≤ y :=
  csInf_le (isCompact_leftSlice hK).bddBelow hy

lemma le_yMax {K : Set (ℝ × ℝ)} (hK : IsCompact K) {y : ℝ} (hy : (0, y) ∈ K) :
    y ≤ yMax K :=
  le_csSup (isCompact_leftSlice hK).bddAbove hy

lemma yMin_shiftY {K : Set (ℝ × ℝ)} (hK : IsCompact K) (hL : ∃ y, (0, y) ∈ K) (s : ℝ) :
    yMin (shiftY s '' K) = yMin K + s := by
  have hshift_L : ∃ y, (0, y) ∈ shiftY s '' K := by
    obtain ⟨y, hy⟩ := hL
    exact ⟨y + s, (0, y), hy, rfl⟩
  have hcomp_s : IsCompact (shiftY s '' K) :=
    hK.image (by unfold shiftY; fun_prop : Continuous _)
  apply le_antisymm
  · exact yMin_le hcomp_s ⟨(0, yMin K), yMin_mem hK hL, rfl⟩
  · have hmem := yMin_mem hcomp_s hshift_L
    rcases hmem with ⟨⟨x, y⟩, hxyK, heq⟩
    simp only [shiftY, Prod.mk.injEq] at heq
    obtain ⟨rfl, hy_eq⟩ := heq
    linarith [yMin_le hK hxyK]

lemma yMax_shiftY {K : Set (ℝ × ℝ)} (hK : IsCompact K) (hL : ∃ y, (0, y) ∈ K) (s : ℝ) :
    yMax (shiftY s '' K) = yMax K + s := by
  have hshift_L : ∃ y, (0, y) ∈ shiftY s '' K := by
    obtain ⟨y, hy⟩ := hL
    exact ⟨y + s, (0, y), hy, rfl⟩
  have hcomp_s : IsCompact (shiftY s '' K) :=
    hK.image (by unfold shiftY; fun_prop : Continuous _)
  apply le_antisymm
  · have hmem := yMax_mem hcomp_s hshift_L
    rcases hmem with ⟨⟨x, y⟩, hxyK, heq⟩
    simp only [shiftY, Prod.mk.injEq] at heq
    obtain ⟨rfl, hy_eq⟩ := heq
    linarith [le_yMax hK hxyK]
  · exact le_yMax hcomp_s ⟨(0, yMax K), yMax_mem hK hL, rfl⟩

/-- Disjoint compact connected crossings have monotone `yMax` with respect to `yMin`. -/
lemma yMax_lt_yMax_of_yMin_lt {l : ℝ} (hl : 0 < l)
    {K K' : Set (ℝ × ℝ)}
    (hK_comp : IsCompact K) (hK_conn : IsConnected K) (hK_x : ∀ p ∈ K, 0 ≤ p.1 ∧ p.1 ≤ l)
    (hK_L : ∃ y, (0, y) ∈ K)
    (hK'_comp : IsCompact K') (hK'_conn : IsConnected K') (hK'_x : ∀ p ∈ K', 0 ≤ p.1 ∧ p.1 ≤ l)
    (hK'_L : ∃ y, (0, y) ∈ K') (hK'_R : ∃ y, (l, y) ∈ K')
    (hdisj : Disjoint K K') (hlt : yMin K < yMin K') :
    yMax K < yMax K' := by
  by_contra hle
  push Not at hle
  have hne : yMax K ≠ yMax K' := by
    intro heq
    have h1 : (0, yMax K) ∈ K := yMax_mem hK_comp hK_L
    have h2 : (0, yMax K) ∈ K' := heq ▸ yMax_mem hK'_comp hK'_L
    exact Set.disjoint_left.mp hdisj h1 h2
  have hgt : yMax K' < yMax K := lt_of_le_of_ne hle hne.symm
  -- Find heights `y₀` strictly below `K ∪ K'` and `y₁` strictly above `K ∪ K'`
  have hU_comp : IsCompact (K ∪ K') := hK_comp.union hK'_comp
  obtain ⟨q_lo, _, hq_lo⟩ := hU_comp.exists_isMinOn (hK_conn.nonempty.mono Set.subset_union_left)
    continuous_snd.continuousOn
  obtain ⟨q_hi, _, hq_hi⟩ := hU_comp.exists_isMaxOn (hK_conn.nonempty.mono Set.subset_union_left)
    continuous_snd.continuousOn
  set y₀ : ℝ := q_lo.2 - 1
  set y₁ : ℝ := q_hi.2 + 1
  have hy₀_lt_K : ∀ q ∈ K, y₀ < q.2 := fun q hq => by
    have h := (isMinOn_iff.mp hq_lo) q (Or.inl hq); linarith
  have hy₀_lt_K' : ∀ q ∈ K', y₀ < q.2 := fun q hq => by
    have h := (isMinOn_iff.mp hq_lo) q (Or.inr hq); linarith
  have hK_lt_y₁ : ∀ q ∈ K, q.2 < y₁ := fun q hq => by
    have h := (isMaxOn_iff.mp hq_hi) q (Or.inl hq); linarith
  have hK'_lt_y₁ : ∀ q ∈ K', q.2 < y₁ := fun q hq => by
    have h := (isMaxOn_iff.mp hq_hi) q (Or.inr hq); linarith
  let Rlo : Set (ℝ × ℝ) := ({0} : Set ℝ) ×ˢ Set.Icc y₀ (yMin K)
  let Rhi : Set (ℝ × ℝ) := ({0} : Set ℝ) ×ˢ Set.Icc (yMax K) y₁
  let S : Set (ℝ × ℝ) := (K ∪ Rlo) ∪ Rhi
  have hRlo_comp : IsCompact Rlo := isCompact_singleton.prod isCompact_Icc
  have hRhi_comp : IsCompact Rhi := isCompact_singleton.prod isCompact_Icc
  have hS_comp : IsCompact S := (hK_comp.union hRlo_comp).union hRhi_comp
  have hy0_le_ymin : y₀ ≤ yMin K := (hy₀_lt_K _ (yMin_mem hK_comp hK_L)).le
  have hymax_le_y1 : yMax K ≤ y₁ := (hK_lt_y₁ _ (yMax_mem hK_comp hK_L)).le
  have hRlo_conn : IsConnected Rlo := isConnected_singleton.prod (isConnected_Icc hy0_le_ymin)
  have hRhi_conn : IsConnected Rhi := isConnected_singleton.prod (isConnected_Icc hymax_le_y1)
  have hK_Rlo_conn : IsConnected (K ∪ Rlo) :=
    ⟨hK_conn.nonempty.mono Set.subset_union_left,
      hK_conn.isPreconnected.union' ⟨(0, yMin K), yMin_mem hK_comp hK_L, rfl, hy0_le_ymin, le_rfl⟩
        hRlo_conn.isPreconnected⟩
  have hS_conn : IsConnected S :=
    ⟨hK_Rlo_conn.nonempty.mono Set.subset_union_left,
      hK_Rlo_conn.isPreconnected.union'
        ⟨(0, yMax K), Or.inl (yMax_mem hK_comp hK_L), rfl, le_rfl, hymax_le_y1⟩
        hRhi_conn.isPreconnected⟩
  have hS_x : ∀ p ∈ S, 0 ≤ p.1 ∧ p.1 ≤ l := by
    rintro p ((hpK | ⟨hx0, _⟩) | ⟨hx0, _⟩)
    · exact hK_x p hpK
    · rw [Set.mem_singleton_iff] at hx0; exact ⟨by linarith, by linarith⟩
    · rw [Set.mem_singleton_iff] at hx0; exact ⟨by linarith, by linarith⟩
  have hS_disj : Disjoint S K' := by
    rw [Set.disjoint_left]
    rintro p ((hpK | ⟨hx0, _, hy_le⟩) | ⟨hx0, hy_ge, _⟩) hpK'
    · exact Set.disjoint_left.mp hdisj hpK hpK'
    · rw [Set.mem_singleton_iff] at hx0
      have hp' : (0, p.2) ∈ K' := by rwa [← hx0]
      linarith [yMin_le hK'_comp hp']
    · rw [Set.mem_singleton_iff] at hx0
      have hp' : (0, p.2) ∈ K' := by rwa [← hx0]
      linarith [le_yMax hK'_comp hp']
  exact disjoint_below_above_general hl hK'_comp hK'_conn hK'_x hK'_L hK'_R
    hS_comp hS_conn hS_x hS_disj (p₁ := (0, y₀)) (p₂ := (0, y₁))
    (Or.inl (Or.inr ⟨Set.mem_singleton 0, le_rfl, hy0_le_ymin⟩)) hy₀_lt_K'
    (Or.inr ⟨Set.mem_singleton 0, hymax_le_y1, le_rfl⟩) hK'_lt_y₁

/-- Monotonicity of `AboveStrip`: if `yMin K < yMin K'`, then `AboveStrip l K' ⊆ AboveStrip l K`. -/
lemma aboveStrip_subset_of_yMin_lt {l : ℝ} (hl : 0 < l)
    {K K' : Set (ℝ × ℝ)}
    (hK_comp : IsCompact K) (hK_conn : IsConnected K) (hK_x : ∀ p ∈ K, 0 ≤ p.1 ∧ p.1 ≤ l)
    (hK_L : ∃ y, (0, y) ∈ K)
    (hK'_comp : IsCompact K') (hK'_conn : IsConnected K') (hK'_x : ∀ p ∈ K', 0 ≤ p.1 ∧ p.1 ≤ l)
    (hK'_L : ∃ y, (0, y) ∈ K') (hK'_R : ∃ y, (l, y) ∈ K')
    (hdisj : Disjoint K K') (hlt : yMin K < yMin K') :
    AboveStrip l K' ⊆ AboveStrip l K := by
  intro p ⟨hpS, y₁, hy₁, hjoin⟩
  -- Pick `y₁' > max(y₁, sup_y (K ∪ K'))` and extend path vertically from `(l/2, y₁)` to `(l/2, y₁')`
  have hU_comp : IsCompact (K ∪ K') := hK_comp.union hK'_comp
  obtain ⟨q_lo, _, hq_lo⟩ := hU_comp.exists_isMinOn (hK_conn.nonempty.mono Set.subset_union_left)
    continuous_snd.continuousOn
  obtain ⟨q_hi, _, hq_hi⟩ := hU_comp.exists_isMaxOn (hK_conn.nonempty.mono Set.subset_union_left)
    continuous_snd.continuousOn
  set y₀ : ℝ := q_lo.2 - 1
  set y₁' : ℝ := max y₁ q_hi.2 + 1
  have hy₁_le : y₁ ≤ y₁' := by linarith [le_max_left y₁ q_hi.2]
  have hseg_sub : ({l / 2} : Set ℝ) ×ˢ Set.Icc y₁ y₁' ⊆ StripOpen l \ K' := by
    rintro ⟨x, y⟩ ⟨rfl, hy_ge, _⟩
    exact ⟨⟨⟨by linarith, by linarith⟩, trivial⟩, fun hmem => by linarith [hy₁ _ hmem]⟩
  have hseg_join : JoinedIn (StripOpen l \ K') (l / 2, y₁) (l / 2, y₁') :=
    (((convex_singleton (l / 2)).prod (convex_Icc y₁ y₁')).isPathConnected
      ⟨(l / 2, y₁), rfl, le_rfl, hy₁_le⟩).joinedIn (l / 2, y₁) ⟨rfl, le_rfl, hy₁_le⟩
      (l / 2, y₁') ⟨rfl, hy₁_le, le_rfl⟩ |>.mono hseg_sub
  obtain ⟨γ, hγ_mem⟩ := hjoin.trans hseg_join
  -- Prove `γ` cannot meet `K`!
  have hγ_disj_K : ∀ t : unitInterval, γ t ∉ K := by
    intro t₀ ht₀K
    let Γimg : Set (ℝ × ℝ) := Set.range γ
    have hΓ_comp : IsCompact Γimg := isCompact_range γ.continuous
    have hΓ_conn : IsConnected Γimg := isConnected_range γ.continuous
    have hy0_le : y₀ ≤ yMin K := by
      have h := (isMinOn_iff.mp hq_lo) (0, yMin K) (Or.inl (yMin_mem hK_comp hK_L)); linarith
    let Rlo : Set (ℝ × ℝ) := ({0} : Set ℝ) ×ˢ Set.Icc y₀ (yMin K)
    let S : Set (ℝ × ℝ) := (K ∪ Rlo) ∪ Γimg
    have hS_comp : IsCompact S := (hK_comp.union (isCompact_singleton.prod isCompact_Icc)).union hΓ_comp
    have hK_Rlo : IsConnected (K ∪ Rlo) :=
      ⟨hK_conn.nonempty.mono Set.subset_union_left,
        hK_conn.isPreconnected.union' ⟨(0, yMin K), yMin_mem hK_comp hK_L, rfl, hy0_le, le_rfl⟩
          (isConnected_singleton.prod (isConnected_Icc hy0_le)).isPreconnected⟩
    have hS_conn : IsConnected S :=
      ⟨hK_Rlo.nonempty.mono Set.subset_union_left,
        hK_Rlo.isPreconnected.union' ⟨γ t₀, Or.inl ht₀K, ⟨t₀, rfl⟩⟩ hΓ_conn.isPreconnected⟩
    have hS_x : ∀ q ∈ S, 0 ≤ q.1 ∧ q.1 ≤ l := by
      rintro q ((hqK | ⟨hx0, _⟩) | ⟨t, rfl⟩)
      · exact hK_x q hqK
      · rw [Set.mem_singleton_iff] at hx0; exact ⟨by linarith, by linarith⟩
      · have := (hγ_mem t).1.1; exact ⟨this.1.le, this.2.le⟩
    have hS_disj : Disjoint S K' := by
      rw [Set.disjoint_left]
      rintro q ((hqK | ⟨hx0, _, hyle⟩) | ⟨t, rfl⟩) hqK'
      · exact Set.disjoint_left.mp hdisj hqK hqK'
      · rw [Set.mem_singleton_iff] at hx0
        have : (0, q.2) ∈ K' := by rwa [← hx0]
        linarith [yMin_le hK'_comp this]
      · exact (hγ_mem t).2 hqK'
    exact disjoint_below_above_general hl hK'_comp hK'_conn hK'_x hK'_L hK'_R
      hS_comp hS_conn hS_x hS_disj (p₁ := (0, y₀)) (p₂ := (l / 2, y₁'))
      (Or.inl (Or.inr ⟨Set.mem_singleton 0, le_rfl, hy0_le⟩))
      (fun q hq => by have h := (isMinOn_iff.mp hq_lo) q (Or.inr hq); dsimp only; linarith)
      (Or.inr ⟨1, γ.target⟩)
      (fun q hq => by have h := (isMaxOn_iff.mp hq_hi) q (Or.inr hq); dsimp only; linarith [le_max_right y₁ q_hi.2])
  refine ⟨hpS, y₁', fun q hq => by have h := (isMaxOn_iff.mp hq_hi) q (Or.inl hq); linarith [le_max_right y₁ q_hi.2], ?_⟩
  exact ⟨γ, fun t => ⟨(hγ_mem t).1, hγ_disj_K t⟩⟩

/-- Monotonicity of `BelowStrip`: if `yMin K < yMin K'`, then `BelowStrip l K ⊆ BelowStrip l K'`. -/
lemma belowStrip_subset_of_yMin_lt {l : ℝ} (hl : 0 < l)
    {K K' : Set (ℝ × ℝ)}
    (hK_comp : IsCompact K) (hK_conn : IsConnected K) (hK_x : ∀ p ∈ K, 0 ≤ p.1 ∧ p.1 ≤ l)
    (hK_L : ∃ y, (0, y) ∈ K) (hK_R : ∃ y, (l, y) ∈ K)
    (hK'_comp : IsCompact K') (hK'_conn : IsConnected K') (hK'_x : ∀ p ∈ K', 0 ≤ p.1 ∧ p.1 ≤ l)
    (hK'_L : ∃ y, (0, y) ∈ K') (hK'_R : ∃ y, (l, y) ∈ K')
    (hdisj : Disjoint K K') (hlt : yMin K < yMin K') :
    BelowStrip l K ⊆ BelowStrip l K' := by
  have hmax_lt : yMax K < yMax K' :=
    yMax_lt_yMax_of_yMin_lt hl hK_comp hK_conn hK_x hK_L hK'_comp hK'_conn hK'_x hK'_L hK'_R hdisj hlt
  intro p ⟨hpS, y₀, hy₀, hjoin⟩
  have hU_comp : IsCompact (K ∪ K') := hK_comp.union hK'_comp
  obtain ⟨q_lo, _, hq_lo⟩ := hU_comp.exists_isMinOn (hK_conn.nonempty.mono Set.subset_union_left)
    continuous_snd.continuousOn
  obtain ⟨q_hi, _, hq_hi⟩ := hU_comp.exists_isMaxOn (hK_conn.nonempty.mono Set.subset_union_left)
    continuous_snd.continuousOn
  set y₀' : ℝ := min y₀ q_lo.2 - 1
  set y₁ : ℝ := q_hi.2 + 1
  have hy₀'_le : y₀' ≤ y₀ := by linarith [min_le_left y₀ q_lo.2]
  have hseg_sub : ({l / 2} : Set ℝ) ×ˢ Set.Icc y₀' y₀ ⊆ StripOpen l \ K := by
    rintro ⟨x, y⟩ ⟨rfl, _, hy_le⟩
    exact ⟨⟨⟨by linarith, by linarith⟩, trivial⟩, fun hmem => by linarith [hy₀ _ hmem]⟩
  have hseg_join : JoinedIn (StripOpen l \ K) (l / 2, y₀) (l / 2, y₀') :=
    (((convex_singleton (l / 2)).prod (convex_Icc y₀' y₀)).isPathConnected
      ⟨(l / 2, y₀), rfl, hy₀'_le, le_rfl⟩).joinedIn (l / 2, y₀) ⟨rfl, hy₀'_le, le_rfl⟩
      (l / 2, y₀') ⟨rfl, le_rfl, hy₀'_le⟩ |>.mono hseg_sub
  obtain ⟨γ, hγ_mem⟩ := hjoin.trans hseg_join
  have hγ_disj_K' : ∀ t : unitInterval, γ t ∉ K' := by
    intro t₀ ht₀K'
    let Γimg : Set (ℝ × ℝ) := Set.range γ
    have hΓ_comp : IsCompact Γimg := isCompact_range γ.continuous
    have hΓ_conn : IsConnected Γimg := isConnected_range γ.continuous
    have hymax_le : yMax K' ≤ y₁ := by
      have h := (isMaxOn_iff.mp hq_hi) (0, yMax K') (Or.inr (yMax_mem hK'_comp hK'_L)); linarith
    let Rhi : Set (ℝ × ℝ) := ({0} : Set ℝ) ×ˢ Set.Icc (yMax K') y₁
    let S : Set (ℝ × ℝ) := (K' ∪ Rhi) ∪ Γimg
    have hS_comp : IsCompact S := (hK'_comp.union (isCompact_singleton.prod isCompact_Icc)).union hΓ_comp
    have hK'_Rhi : IsConnected (K' ∪ Rhi) :=
      ⟨hK'_conn.nonempty.mono Set.subset_union_left,
        hK'_conn.isPreconnected.union' ⟨(0, yMax K'), yMax_mem hK'_comp hK'_L, rfl, le_rfl, hymax_le⟩
          (isConnected_singleton.prod (isConnected_Icc hymax_le)).isPreconnected⟩
    have hS_conn : IsConnected S :=
      ⟨hK'_Rhi.nonempty.mono Set.subset_union_left,
        hK'_Rhi.isPreconnected.union' ⟨γ t₀, Or.inl ht₀K', ⟨t₀, rfl⟩⟩ hΓ_conn.isPreconnected⟩
    have hS_x : ∀ q ∈ S, 0 ≤ q.1 ∧ q.1 ≤ l := by
      rintro q ((hqK' | ⟨hx0, _⟩) | ⟨t, rfl⟩)
      · exact hK'_x q hqK'
      · rw [Set.mem_singleton_iff] at hx0; exact ⟨by linarith, by linarith⟩
      · have := (hγ_mem t).1.1; exact ⟨this.1.le, this.2.le⟩
    have hS_disj : Disjoint S K := by
      rw [Set.disjoint_left]
      rintro q ((hqK' | ⟨hx0, hyge, _⟩) | ⟨t, rfl⟩) hqK
      · exact Set.disjoint_left.mp hdisj hqK hqK'
      · rw [Set.mem_singleton_iff] at hx0
        have : (0, q.2) ∈ K := by rwa [← hx0]
        linarith [le_yMax hK_comp this]
      · exact (hγ_mem t).2 hqK
    exact disjoint_below_above_general hl hK_comp hK_conn hK_x hK_L hK_R
      hS_comp hS_conn hS_x hS_disj (p₁ := (l / 2, y₀')) (p₂ := (0, y₁))
      (Or.inr ⟨1, γ.target⟩)
      (fun q hq => by have h := (isMinOn_iff.mp hq_lo) q (Or.inl hq); dsimp only; linarith [min_le_right y₀ q_lo.2])
      (Or.inl (Or.inr ⟨Set.mem_singleton 0, hymax_le, le_rfl⟩))
      (fun q hq => by have h := (isMaxOn_iff.mp hq_hi) q (Or.inl hq); dsimp only; linarith)
  refine ⟨hpS, y₀', fun q hq => by have h := (isMinOn_iff.mp hq_lo) q (Or.inr hq); linarith [min_le_right y₀ q_lo.2], ?_⟩
  exact ⟨γ, fun t => ⟨(hγ_mem t).1, hγ_disj_K' t⟩⟩

/-- Every point of `AboveStrip l K` has `y ≥ inf_y K`. -/
lemma aboveStrip_y_ge {l : ℝ} (hl : 0 < l)
    {K : Set (ℝ × ℝ)} (hK_comp : IsCompact K) (hK_conn : IsConnected K)
    (hK_x : ∀ p ∈ K, 0 ≤ p.1 ∧ p.1 ≤ l) (hK_L : ∃ y, (0, y) ∈ K) (hK_R : ∃ y, (l, y) ∈ K)
    {yB : ℝ} (hyB : ∀ q ∈ K, yB ≤ q.2) {p : ℝ × ℝ} (hp : p ∈ AboveStrip l K) :
    yB ≤ p.2 := by
  by_contra hlt; push Not at hlt
  have hbel : p ∈ BelowStrip l K := mem_belowStrip_of_lt hl hp.1 (fun q hq => hlt.trans_le (hyB q hq))
  exact Set.disjoint_left.mp (disjoint_belowStrip_aboveStrip hl hK_comp hK_conn hK_x hK_L hK_R) hbel hp

/-- Every point of `BelowStrip l K` has `y ≤ sup_y K`. -/
lemma belowStrip_y_le {l : ℝ} (hl : 0 < l)
    {K : Set (ℝ × ℝ)} (hK_comp : IsCompact K) (hK_conn : IsConnected K)
    (hK_x : ∀ p ∈ K, 0 ≤ p.1 ∧ p.1 ≤ l) (hK_L : ∃ y, (0, y) ∈ K) (hK_R : ∃ y, (l, y) ∈ K)
    {yT : ℝ} (hyT : ∀ q ∈ K, q.2 ≤ yT) {p : ℝ × ℝ} (hp : p ∈ BelowStrip l K) :
    p.2 ≤ yT := by
  by_contra hgt; push Not at hgt
  have hab : p ∈ AboveStrip l K := mem_aboveStrip_of_gt hl hp.1 (fun q hq => (hyT q hq).trans_lt hgt)
  exact Set.disjoint_left.mp (disjoint_belowStrip_aboveStrip hl hK_comp hK_conn hK_x hK_L hK_R) hp hab

/-- If `K, G ⊆ [0, l] × ℝ` are disjoint compact connected crossings with `yMin K < yMin G`,
then `G ∩ StripOpen l ⊆ AboveStrip l K`. -/
lemma crossing_interior_mem_aboveStrip {l : ℝ} (hl : 0 < l)
    {K G : Set (ℝ × ℝ)}
    (hK_comp : IsCompact K) (hK_conn : IsConnected K) (hK_x : ∀ p ∈ K, 0 ≤ p.1 ∧ p.1 ≤ l)
    (hK_L : ∃ y, (0, y) ∈ K)
    (hG_comp : IsCompact G) (hG_conn : IsConnected G) (hG_x : ∀ p ∈ G, 0 ≤ p.1 ∧ p.1 ≤ l)
    (hG_L : ∃ y, (0, y) ∈ G) (hG_R : ∃ y, (l, y) ∈ G)
    (hdisj : Disjoint K G) (hlt : yMin K < yMin G) :
    G ∩ StripOpen l ⊆ AboveStrip l K := by
  have hmax_lt : yMax K < yMax G :=
    yMax_lt_yMax_of_yMin_lt hl hK_comp hK_conn hK_x hK_L hG_comp hG_conn hG_x hG_L hG_R hdisj hlt
  have hU_comp : IsCompact (K ∪ G) := hK_comp.union hG_comp
  obtain ⟨q_hi, _, hq_hi⟩ := hU_comp.exists_isMaxOn (hK_conn.nonempty.mono Set.subset_union_left)
    continuous_snd.continuousOn
  set y₁ : ℝ := q_hi.2 + 1
  have hymax_le : yMax G ≤ y₁ := by
    have h := (isMaxOn_iff.mp hq_hi) (0, yMax G) (Or.inr (yMax_mem hG_comp hG_L)); linarith
  let Rhi : Set (ℝ × ℝ) := ({0} : Set ℝ) ×ˢ Set.Icc (yMax G) y₁
  let S : Set (ℝ × ℝ) := G ∪ Rhi
  have hS_comp : IsCompact S := hG_comp.union (isCompact_singleton.prod isCompact_Icc)
  have hS_conn : IsConnected S :=
    ⟨hG_conn.nonempty.mono Set.subset_union_left,
      hG_conn.isPreconnected.union' ⟨(0, yMax G), yMax_mem hG_comp hG_L, rfl, le_rfl, hymax_le⟩
        (isConnected_singleton.prod (isConnected_Icc hymax_le)).isPreconnected⟩
  have hS_x : ∀ q ∈ S, 0 ≤ q.1 ∧ q.1 ≤ l := by
    rintro q (hqG | ⟨hx0, _⟩)
    · exact hG_x q hqG
    · rw [Set.mem_singleton_iff] at hx0; exact ⟨by linarith, by linarith⟩
  have hS_disj : Disjoint S K := by
    rw [Set.disjoint_left]
    rintro q (hqG | ⟨hx0, hyge, _⟩) hqK
    · exact Set.disjoint_left.mp hdisj hqK hqG
    · rw [Set.mem_singleton_iff] at hx0
      have : (0, q.2) ∈ K := by rwa [← hx0]
      linarith [le_yMax hK_comp this]
  obtain ⟨δ₀, hδ₀_pos, hδ₀_thick⟩ := exists_thickening_disjoint_closed hS_comp hK_comp.isClosed hS_disj
  set δ : ℝ := min (δ₀ / 2) (l / 8)
  have hδ_pos : 0 < δ := lt_min (half_pos hδ₀_pos) (by linarith)
  have hδ_l : δ < l / 4 := by linarith [min_le_right (δ₀ / 2) (l / 8)]
  have hδ_δ₀ : δ < δ₀ := by linarith [min_le_left (δ₀ / 2) (l / 8)]
  have hV_props := halfBallThickening_isConnected hl hδ_pos hδ_l hS_conn hS_x
  set V : Set (ℝ × ℝ) := ⋃ w ∈ S, StripOpen l ∩ Metric.ball w δ
  have hV_path : IsPathConnected V := hV_props.1.isConnected_iff_isPathConnected.mp hV_props.2
  have hV_sub : V ⊆ StripOpen l \ K := by
    rintro q hq
    rcases Set.mem_iUnion₂.mp hq with ⟨w, hwS, hqS, hqball⟩
    refine ⟨hqS, fun hqK => ?_⟩
    exact Set.disjoint_left.mp hδ₀_thick
      (Metric.mem_thickening_iff.mpr ⟨w, hwS, (Metric.mem_ball.mp hqball).trans hδ_δ₀⟩) hqK
  -- Anchor point `(δ/2, y₁) ∈ V ∩ AboveStrip l K`
  have hanc_V : (δ / 2, y₁) ∈ V := by
    refine Set.mem_iUnion₂.mpr ⟨(0, y₁), Or.inr ⟨Set.mem_singleton 0, hymax_le, le_rfl⟩,
      ⟨⟨by linarith, by linarith⟩, trivial⟩, ?_⟩
    rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    simp [abs_of_pos (half_pos hδ_pos), hδ_pos]
  have hanc_ab : (δ / 2, y₁) ∈ AboveStrip l K :=
    mem_aboveStrip_of_gt hl (hV_sub hanc_V).1 (fun q hq => by have h := (isMaxOn_iff.mp hq_hi) q (Or.inl hq); linarith)
  obtain ⟨_, y₁', hy₁', hjoin_anc⟩ := hanc_ab
  intro p ⟨hpG, hpS⟩
  have hpV : p ∈ V := Set.mem_biUnion (Or.inl hpG) ⟨hpS, Metric.mem_ball_self hδ_pos⟩
  have hjoin_p : JoinedIn (StripOpen l \ K) p (δ / 2, y₁) :=
    (hV_path.joinedIn p hpV (δ / 2, y₁) hanc_V).mono hV_sub
  exact ⟨hpS, y₁', hy₁', hjoin_p.trans hjoin_anc⟩

/-- Symmetric version: if `yMin G < yMin K`, then `G ∩ StripOpen l ⊆ BelowStrip l K`. -/
lemma crossing_interior_mem_belowStrip {l : ℝ} (hl : 0 < l)
    {G K : Set (ℝ × ℝ)}
    (hG_comp : IsCompact G) (hG_conn : IsConnected G) (hG_x : ∀ p ∈ G, 0 ≤ p.1 ∧ p.1 ≤ l)
    (hG_L : ∃ y, (0, y) ∈ G)
    (hK_comp : IsCompact K) (_hK_conn : IsConnected K)
    (hdisj : Disjoint G K) (hlt : yMin G < yMin K) :
    G ∩ StripOpen l ⊆ BelowStrip l K := by
  have hU_comp : IsCompact (G ∪ K) := hG_comp.union hK_comp
  obtain ⟨q_lo, _, hq_lo⟩ := hU_comp.exists_isMinOn (hG_conn.nonempty.mono Set.subset_union_left)
    continuous_snd.continuousOn
  set y₀ : ℝ := q_lo.2 - 1
  have hymin_ge : y₀ ≤ yMin G := by
    have h := (isMinOn_iff.mp hq_lo) (0, yMin G) (Or.inl (yMin_mem hG_comp hG_L)); linarith
  let Rlo : Set (ℝ × ℝ) := ({0} : Set ℝ) ×ˢ Set.Icc y₀ (yMin G)
  let S : Set (ℝ × ℝ) := G ∪ Rlo
  have hS_comp : IsCompact S := hG_comp.union (isCompact_singleton.prod isCompact_Icc)
  have hS_conn : IsConnected S :=
    ⟨hG_conn.nonempty.mono Set.subset_union_left,
      hG_conn.isPreconnected.union' ⟨(0, yMin G), yMin_mem hG_comp hG_L, rfl, hymin_ge, le_rfl⟩
        (isConnected_singleton.prod (isConnected_Icc hymin_ge)).isPreconnected⟩
  have hS_x : ∀ q ∈ S, 0 ≤ q.1 ∧ q.1 ≤ l := by
    rintro q (hqG | ⟨hx0, _⟩)
    · exact hG_x q hqG
    · rw [Set.mem_singleton_iff] at hx0; exact ⟨by linarith, by linarith⟩
  have hS_disj : Disjoint S K := by
    rw [Set.disjoint_left]
    rintro q (hqG | ⟨hx0, _, hyle⟩) hqK
    · exact Set.disjoint_left.mp hdisj hqG hqK
    · rw [Set.mem_singleton_iff] at hx0
      have : (0, q.2) ∈ K := by rwa [← hx0]
      linarith [yMin_le hK_comp this]
  obtain ⟨δ₀, hδ₀_pos, hδ₀_thick⟩ := exists_thickening_disjoint_closed hS_comp hK_comp.isClosed hS_disj
  set δ : ℝ := min (δ₀ / 2) (l / 8)
  have hδ_pos : 0 < δ := lt_min (half_pos hδ₀_pos) (by linarith)
  have hδ_l : δ < l / 4 := by linarith [min_le_right (δ₀ / 2) (l / 8)]
  have hδ_δ₀ : δ < δ₀ := by linarith [min_le_left (δ₀ / 2) (l / 8)]
  have hV_props := halfBallThickening_isConnected hl hδ_pos hδ_l hS_conn hS_x
  set V : Set (ℝ × ℝ) := ⋃ w ∈ S, StripOpen l ∩ Metric.ball w δ
  have hV_path : IsPathConnected V := hV_props.1.isConnected_iff_isPathConnected.mp hV_props.2
  have hV_sub : V ⊆ StripOpen l \ K := by
    rintro q hq
    rcases Set.mem_iUnion₂.mp hq with ⟨w, hwS, hqS, hqball⟩
    refine ⟨hqS, fun hqK => ?_⟩
    exact Set.disjoint_left.mp hδ₀_thick
      (Metric.mem_thickening_iff.mpr ⟨w, hwS, (Metric.mem_ball.mp hqball).trans hδ_δ₀⟩) hqK
  have hanc_V : (δ / 2, y₀) ∈ V := by
    refine Set.mem_iUnion₂.mpr ⟨(0, y₀), Or.inr ⟨Set.mem_singleton 0, le_rfl, hymin_ge⟩,
      ⟨⟨by linarith, by linarith⟩, trivial⟩, ?_⟩
    rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    simp [abs_of_pos (half_pos hδ_pos), hδ_pos]
  have hanc_bel : (δ / 2, y₀) ∈ BelowStrip l K :=
    mem_belowStrip_of_lt hl (hV_sub hanc_V).1 (fun q hq => by have h := (isMinOn_iff.mp hq_lo) q (Or.inr hq); linarith)
  obtain ⟨_, y₀', hy₀', hjoin_anc⟩ := hanc_bel
  intro p ⟨hpG, hpS⟩
  have hpV : p ∈ V := Set.mem_biUnion (Or.inl hpG) ⟨hpS, Metric.mem_ball_self hδ_pos⟩
  have hjoin_p : JoinedIn (StripOpen l \ K) p (δ / 2, y₀) :=
    (hV_path.joinedIn p hpV (δ / 2, y₀) hanc_V).mono hV_sub
  exact ⟨hpS, y₀', hy₀', hjoin_p.trans hjoin_anc⟩

/-! ### 2. Periodicity measure bound and greedy block partition -/

/-- A measurable subset of `ℝ` disjoint from all its nonzero `2π ℤ`-translates has Lebesgue measure `≤ 2π`. -/
lemma volume_le_two_pi_of_disjoint_shifts {E : Set ℝ} (hE_meas : MeasurableSet E)
    (hdisj : ∀ q : ℤ, q ≠ 0 → Disjoint E ((fun y => y + 2 * Real.pi * (q : ℝ)) '' E)) :
    volume E ≤ ENNReal.ofReal (2 * Real.pi) := by
  let I (q : ℤ) : Set ℝ := Set.Ico (2 * Real.pi * (q : ℝ)) (2 * Real.pi * ((q : ℝ) + 1))
  let F (q : ℤ) : Set ℝ := (fun y => y + 2 * Real.pi * (q : ℝ)) ⁻¹' (E ∩ I q)
  have hI_cov : (⋃ q : ℤ, I q) = Set.univ := by
    ext y; simp only [Set.mem_iUnion, Set.mem_univ, iff_true, I, Set.mem_Ico]
    refine ⟨⌊y / (2 * Real.pi)⌋, ?_, ?_⟩
    · have h1 := Int.floor_le (y / (2 * Real.pi))
      have := (le_div_iff₀ (by positivity : 0 < 2 * Real.pi)).mp h1
      linarith
    · have h2 := Int.lt_floor_add_one (y / (2 * Real.pi))
      have := (div_lt_iff₀ (by positivity : 0 < 2 * Real.pi)).mp h2
      linarith
  have hE_eq : E = ⋃ q : ℤ, (E ∩ I q) := by
    rw [← Set.inter_iUnion, hI_cov, Set.inter_univ]
  have hF_meas : ∀ q : ℤ, MeasurableSet (F q) := fun q =>
    (hE_meas.inter measurableSet_Ico).preimage (measurable_id.add measurable_const)
  have hF_sub : ∀ q : ℤ, F q ⊆ Set.Ico 0 (2 * Real.pi) := by
    intro q y hy
    have hI := hy.2
    simp only [I, Set.mem_Ico] at hI
    exact ⟨by linarith, by linarith⟩
  have hF_disj : Pairwise (Function.onFun Disjoint F) := by
    intro q₁ q₂ hne
    rw [Function.onFun, Set.disjoint_left]
    intro y hy₁ hy₂
    have h1 : y + 2 * Real.pi * (q₁ : ℝ) ∈ E := hy₁.1
    have h2 : y + 2 * Real.pi * (q₂ : ℝ) ∈ E := hy₂.1
    have hq_ne : q₁ - q₂ ≠ 0 := sub_ne_zero.mpr hne
    have hmem : y + 2 * Real.pi * (q₁ : ℝ) ∈
        (fun z => z + 2 * Real.pi * ((q₁ - q₂ : ℤ) : ℝ)) '' E := by
      refine ⟨y + 2 * Real.pi * (q₂ : ℝ), h2, ?_⟩
      push_cast; ring
    exact Set.disjoint_left.mp (hdisj (q₁ - q₂) hq_ne) h1 hmem
  have hF_vol : ∀ q : ℤ, volume (E ∩ I q) = volume (F q) := by
    intro q
    dsimp [F]
    exact (measure_preimage_add_right (volume : Measure ℝ) (2 * Real.pi * (q : ℝ)) (E ∩ I q)).symm
  calc volume E = volume (⋃ q : ℤ, (E ∩ I q)) := by rw [← hE_eq]
    _ ≤ ∑' q : ℤ, volume (E ∩ I q) := measure_iUnion_le _
    _ = ∑' q : ℤ, volume (F q) := by simp_rw [hF_vol]
    _ = volume (⋃ q : ℤ, F q) := (measure_iUnion hF_disj hF_meas).symm
    _ ≤ volume (Set.Ico (0 : ℝ) (2 * Real.pi)) := measure_mono (Set.iUnion_subset hF_sub)
    _ = ENNReal.ofReal (2 * Real.pi) := by rw [Real.volume_Ico, sub_zero]

/-- Greedy block partition of `{0, ..., m - 1}` with non-negative weights summing to `≤ S`:
produces `N ≤ S + 1` consecutive blocks `[a s, b s]` whose internal sums `∑_{r ∈ [a s, b s)} v r ≤ 1`. -/
lemma exists_greedy_partition : ∀ (m : ℕ) (_hm : 0 < m) (v : ℕ → ℝ)
    (_hv : ∀ r < m, 0 ≤ v r) {S : ℝ} (_hS : 0 ≤ S)
    (_hsum : ∑ r ∈ Finset.range m, v r ≤ S),
    ∃ (N : ℕ) (a b : ℕ → ℕ),
      1 ≤ N ∧ (N : ℝ) ≤ S + 1 ∧
      a 0 = 0 ∧ b (N - 1) = m - 1 ∧
      (∀ s < N, a s ≤ b s ∧ b s < m) ∧
      (∀ s, s + 1 < N → a (s + 1) = b s + 1) ∧
      (∀ s < N, ∑ r ∈ Finset.Ico (a s) (b s), v r ≤ 1) := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm v hv S hS hsum
    by_cases hall : ∑ r ∈ Finset.range m, v r ≤ 1
    · refine ⟨1, fun _ => 0, fun _ => m - 1, le_rfl, by push_cast; linarith, rfl, rfl, ?_, ?_, ?_⟩
      · intro s hs; dsimp only; exact ⟨Nat.zero_le _, by omega⟩
      · intro s hs; omega
      · intro s hs
        have : s = 0 := by omega
        subst this
        have hsub : Finset.Ico 0 (m - 1) ⊆ Finset.range m := by
          intro r hr; simp only [Finset.mem_Ico, Finset.mem_range] at hr ⊢; omega
        exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun r hr _ =>
          hv r (Finset.mem_range.mp hr)).trans hall
    · push Not at hall
      -- Smallest `k < m` with `1 < ∑ r ∈ Finset.range (k + 1), v r`
      classical
      have hex : ∃ k, 1 < ∑ r ∈ Finset.range (k + 1), v r := ⟨m - 1, by rwa [Nat.sub_add_cancel hm]⟩
      set k := Nat.find hex
      have hk_gt : 1 < ∑ r ∈ Finset.range (k + 1), v r := Nat.find_spec hex
      have hk_lt_m : k < m := by
        have hle : k ≤ m - 1 := Nat.find_min' hex (by rwa [Nat.sub_add_cancel hm])
        omega
      have hk_prev : ∑ r ∈ Finset.range k, v r ≤ 1 := by
        by_cases hk0 : k = 0
        · rw [hk0]; simp
        · have hnot : ¬ (1 < ∑ r ∈ Finset.range ((k - 1) + 1), v r) :=
            Nat.find_min hex (show k - 1 < k by omega)
          rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero hk0)] at hnot
          exact le_of_not_gt hnot
      by_cases hlast : k = m - 1
      · refine ⟨1, fun _ => 0, fun _ => m - 1, le_rfl, by push_cast; linarith, rfl, rfl, ?_, ?_, ?_⟩
        · intro s hs; dsimp only; exact ⟨Nat.zero_le _, by omega⟩
        · intro s hs; omega
        · intro s hs
          have : s = 0 := by omega
          subst this
          rw [← hlast, Nat.Ico_zero_eq_range]
          exact hk_prev
      · -- Split at `k + 1 < m` and recurse on the tail `m' = m - (k + 1) < m`!
        have hk1_lt : k + 1 < m := by omega
        set m' : ℕ := m - (k + 1)
        have hm'_pos : 0 < m' := by omega
        have hm'_lt : m' < m := by omega
        let v' : ℕ → ℝ := fun r => v (k + 1 + r)
        have hv'_nn : ∀ r < m', 0 ≤ v' r := fun r hr => hv (k + 1 + r) (by omega)
        have hsplit : ∑ r ∈ Finset.range m, v r =
            (∑ r ∈ Finset.range (k + 1), v r) + ∑ r ∈ Finset.range m', v' r := by
          have hm_eq : m = (k + 1) + m' := by omega
          conv_lhs => rw [hm_eq, Finset.sum_range_add]
        have htail_nn : 0 ≤ ∑ r ∈ Finset.range m', v' r :=
          Finset.sum_nonneg fun r hr => hv'_nn r (Finset.mem_range.mp hr)
        have hS'_nn : 0 ≤ S - 1 := by linarith
        have htail_sum : ∑ r ∈ Finset.range m', v' r ≤ S - 1 := by linarith
        obtain ⟨N', a', b', hN'1, hN'le, ha'0, hb'last, hab', hstep', hsum'⟩ :=
          ih m' hm'_lt hm'_pos v' hv'_nn hS'_nn htail_sum
        let a : ℕ → ℕ := fun s => if s = 0 then 0 else k + 1 + a' (s - 1)
        let b : ℕ → ℕ := fun s => if s = 0 then k else k + 1 + b' (s - 1)
        refine ⟨N' + 1, a, b, by omega, by push_cast; linarith, by simp [a], ?_, ?_, ?_, ?_⟩
        · dsimp [b]
          have hne : N' ≠ 0 := by omega
          simp only [hne, ↓reduceIte, hb'last]
          omega
        · intro s hs
          by_cases hs0 : s = 0
          · subst hs0; simp [a, b, hk_lt_m]
          · dsimp [a, b]
            simp only [hs0, ↓reduceIte]
            have h1 := hab' (s - 1) (by omega)
            omega
        · intro s hs
          by_cases hs0 : s = 0
          · subst hs0
            dsimp [a, b]
            simp [ha'0]
          · dsimp [a, b]
            simp only [hs0, ↓reduceIte]
            have hst := hstep' (s - 1) (by omega)
            have hs_eq : (s - 1) + 1 = s := by omega
            rw [hs_eq] at hst
            omega
        · intro s hs
          by_cases hs0 : s = 0
          · subst hs0
            dsimp [a, b]
            rw [Nat.Ico_zero_eq_range]
            exact hk_prev
          · dsimp [a, b]
            simp only [hs0, ↓reduceIte]
            have hrew : ∑ r ∈ Finset.Ico (k + 1 + a' (s - 1)) (k + 1 + b' (s - 1)), v r =
                ∑ r ∈ Finset.Ico (a' (s - 1)) (b' (s - 1)), v' r := by
              rw [add_comm (k + 1) (a' (s - 1)), add_comm (k + 1) (b' (s - 1)), ← Finset.sum_Ico_add']
              refine Finset.sum_congr rfl fun r _ => ?_
              dsimp [v']; congr 1; omega
            rw [hrew]
            exact hsum' (s - 1) (by omega)

/-! ### 3. Master strip-decomposition theorem for a finite family of avoidable crossings -/

/-- Master strip-decomposition theorem: given a finite family of pairwise disjoint compact connected
crossings `U : Fin m → Set ℂ` of `{1 ≤ ‖z‖ ≤ e^l}` that are each avoidable by a continuous crossing
of `{1 ≤ ‖z‖ ≤ e^l}`, there exist `N ≤ 2π l + 1` bounded open strips `W : Fin N → Set (ℝ × ℝ)`
with vertical slice measure `≤ 4π`, total area `≤ 2π l + 1`, at most `2` lifts per point in `(0, l) × ℝ`,
and a block assignment `block : Fin m → Fin N` capturing every continuous avoiding crossing! -/
theorem finite_avoidable_strip_cover {l : ℝ} (hl : 10 ≤ l)
    {m : ℕ} (hm : 0 < m) (U : Fin m → Set ℂ)
    (hU_disj : ∀ i j : Fin m, i ≠ j → Disjoint (U i) (U j))
    (hU_props : ∀ i : Fin m, IsCompact (U i) ∧ IsConnected (U i) ∧
      (∀ z ∈ U i, 1 ≤ ‖z‖ ∧ ‖z‖ ≤ Real.exp l) ∧
      (∃ z ∈ U i, ‖z‖ = 1) ∧ (∃ z ∈ U i, ‖z‖ = Real.exp l))
    (hU_avoid : ∀ i : Fin m, ∃ (γ : ℝ → ℂ), ContinuousOn γ (Set.Icc 0 1) ∧
      ‖γ 0‖ = 1 ∧ ‖γ 1‖ = Real.exp l ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, 1 ≤ ‖γ t‖ ∧ ‖γ t‖ ≤ Real.exp l) ∧
      Disjoint (U i) (γ '' Set.Icc 0 1)) :
    ∃ (N : ℕ) (W : Fin N → Set (ℝ × ℝ)) (M : Fin N → ℝ) (block : Fin m → Fin N),
      1 ≤ N ∧ (N : ℝ) ≤ 2 * Real.pi * l + 1 ∧
      (∀ s : Fin N, 1 ≤ M s) ∧
      (∀ s : Fin N, IsOpen (W s)) ∧
      (∀ s : Fin N, W s ⊆ Set.Ioo 0 l ×ˢ Set.Ioo (-(M s)) (M s)) ∧
      (∀ s : Fin N, ∀ x ∈ Set.Ioo (0 : ℝ) l, volume {y : ℝ | (x, y) ∈ W s} ≤ ENNReal.ofReal (4 * Real.pi)) ∧
      (∀ s : Fin N, ∫ x in (0 : ℝ)..l, (volume {y : ℝ | (x, y) ∈ W s}).toReal ≤ 2 * Real.pi * l + 1) ∧
      (∀ s : Fin N, ∀ x ∈ Set.Ioo (0 : ℝ) l, ∀ y : ℝ,
        ∃ q₁ q₂ : ℤ, ∀ q : ℤ, (x, y + 2 * Real.pi * (q : ℝ)) ∈ W s → q = q₁ ∨ q = q₂) ∧
      (∀ i : Fin m, ∀ (γ : ℝ → ℂ) (a b : ℝ), a < b → ContinuousOn γ (Set.Icc a b) →
        ‖γ a‖ = 1 → ‖γ b‖ = Real.exp l →
        (∀ t ∈ Set.Ioo a b, 1 < ‖γ t‖ ∧ ‖γ t‖ < Real.exp l) →
        Disjoint (U i) (γ '' Set.Icc a b) →
        ∃ Γ : ℝ → ℝ × ℝ, ContinuousOn Γ (Set.Icc a b) ∧
          (∀ t ∈ Set.Icc a b, expMap (Γ t) = γ t) ∧
          (∀ t ∈ Set.Ioo a b, Γ t ∈ W (block i))) := by
  classical
  have hl_pos : 0 < l := by linarith
  -- Step 1: Lift each `U i` to a compact connected crossing `K0 i` normalized so `yMin (K0 i) ∈ [0, 2π)`
  have hlift_each : ∀ i : Fin m, ∃ K : Set (ℝ × ℝ),
      IsCompact K ∧ IsConnected K ∧ (∀ p ∈ K, 0 ≤ p.1 ∧ p.1 ≤ l) ∧
      (∃ y, (0, y) ∈ K) ∧ (∃ y, (l, y) ∈ K) ∧
      expMap '' K = U i ∧
      (∀ q : ℤ, q ≠ 0 → Disjoint K (shiftY (2 * Real.pi * (q : ℝ)) '' K)) ∧
      expMap ⁻¹' U i = ⋃ q : ℤ, shiftY (2 * Real.pi * (q : ℝ)) '' K ∧
      0 ≤ yMin K ∧ yMin K < 2 * Real.pi := by
    intro i
    obtain ⟨hUc, hUconn, hUann, ⟨zL, hzLU, hzL1⟩, ⟨zR, hzRU, hzRl⟩⟩ := hU_props i
    obtain ⟨K₁, hK₁c, hK₁conn, hK₁x, hK₁exp, hK₁disj, hK₁pre⟩ :=
      exists_compact_lift_of_avoidable hl_pos hUc hUconn hUann (hU_avoid i)
    have hK₁L : ∃ y, (0, y) ∈ K₁ := by
      have : zL ∈ expMap '' K₁ := hK₁exp.symm ▸ hzLU
      rcases this with ⟨⟨x, y⟩, hxyK, hxy_eq⟩
      have hx0 : x = 0 := Real.exp_injective (by rw [Real.exp_zero, ← norm_expMap (x, y), hxy_eq, hzL1])
      subst hx0; exact ⟨y, hxyK⟩
    have hK₁R : ∃ y, (l, y) ∈ K₁ := by
      have : zR ∈ expMap '' K₁ := hK₁exp.symm ▸ hzRU
      rcases this with ⟨⟨x, y⟩, hxyK, hxy_eq⟩
      have hxl : x = l := by
        have : Real.exp x = Real.exp l := by rw [← norm_expMap (x, y), hxy_eq, hzRl]
        exact Real.exp_injective this
      subst hxl; exact ⟨y, hxyK⟩
    set q0 : ℤ := -⌊yMin K₁ / (2 * Real.pi)⌋
    let K : Set (ℝ × ℝ) := shiftY (2 * Real.pi * (q0 : ℝ)) '' K₁
    have hsh_cont : Continuous (shiftY (2 * Real.pi * (q0 : ℝ))) := by unfold shiftY; fun_prop
    refine ⟨K, hK₁c.image hsh_cont, hK₁conn.image _ hsh_cont.continuousOn, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rintro _ ⟨p, hp, rfl⟩; exact hK₁x p hp
    · obtain ⟨y, hy⟩ := hK₁L; exact ⟨y + 2 * Real.pi * (q0 : ℝ), (0, y), hy, rfl⟩
    · obtain ⟨y, hy⟩ := hK₁R; exact ⟨y + 2 * Real.pi * (q0 : ℝ), (l, y), hy, rfl⟩
    · rw [← hK₁exp]; ext z; constructor
      · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩; exact ⟨p, hp, (expMap_shiftY_two_pi p q0).symm⟩
      · rintro ⟨p, hp, rfl⟩; exact ⟨shiftY (2 * Real.pi * (q0 : ℝ)) p, ⟨p, hp, rfl⟩, expMap_shiftY_two_pi p q0⟩
    · intro q hq
      rw [Set.disjoint_left]
      rintro _ ⟨p₁, hp₁, rfl⟩ ⟨_, ⟨p₂, hp₂, rfl⟩, heq⟩
      have h1 : p₁ = shiftY (2 * Real.pi * (q : ℝ)) p₂ := by
        have hfst := congrArg Prod.fst heq
        have hsnd := congrArg Prod.snd heq
        dsimp only [shiftY] at hfst hsnd
        exact Prod.ext hfst.symm (by dsimp only [shiftY]; linarith)
      exact Set.disjoint_left.mp (hK₁disj q hq) hp₁ ⟨p₂, hp₂, h1.symm⟩
    · rw [hK₁pre]; ext p; simp only [Set.mem_iUnion, Set.mem_image, K]
      constructor
      · rintro ⟨q, p', hp', rfl⟩
        refine ⟨q - q0, shiftY (2 * Real.pi * (q0 : ℝ)) p', ⟨p', hp', rfl⟩, ?_⟩
        ext <;> simp [shiftY]; ring
      · rintro ⟨q, _, ⟨p', hp', rfl⟩, rfl⟩
        refine ⟨q + q0, p', hp', ?_⟩
        ext <;> simp [shiftY]; ring
    · rw [yMin_shiftY hK₁c hK₁L]
      have h1 := Int.floor_le (yMin K₁ / (2 * Real.pi))
      have h2 := (le_div_iff₀ (by positivity : 0 < 2 * Real.pi)).mp h1
      have hqeq : (q0 : ℝ) = -(⌊yMin K₁ / (2 * Real.pi)⌋ : ℝ) := by simp [q0]
      rw [hqeq]; linarith
    · rw [yMin_shiftY hK₁c hK₁L]
      have h1 := Int.lt_floor_add_one (yMin K₁ / (2 * Real.pi))
      have h2 := (div_lt_iff₀ (by positivity : 0 < 2 * Real.pi)).mp h1
      have hqeq : (q0 : ℝ) = -(⌊yMin K₁ / (2 * Real.pi)⌋ : ℝ) := by simp [q0]
      rw [hqeq]; linarith
  choose K0 hK0_comp hK0_conn hK0_x hK0_L hK0_R hK0_exp hK0_disj_self hK0_pre hK0_ymin0 hK0_ymin2pi
    using hlift_each
  -- All `yMin (K0 i)` are pairwise distinct because `U i` are pairwise disjoint!
  have hyMin_inj : Function.Injective (fun i : Fin m => yMin (K0 i)) := by
    intro i j hij
    dsimp only at hij
    by_contra hne
    have h1 : expMap (0, yMin (K0 i)) ∈ U i := by
      rw [← hK0_exp i]; exact ⟨(0, yMin (K0 i)), yMin_mem (hK0_comp i) (hK0_L i), rfl⟩
    have h2 : expMap (0, yMin (K0 i)) ∈ U j := by
      rw [hij, ← hK0_exp j]; exact ⟨(0, yMin (K0 j)), yMin_mem (hK0_comp j) (hK0_L j), rfl⟩
    exact Set.disjoint_left.mp (hU_disj i j hne) h1 h2
  -- Step 2: Sort `Fin m` by increasing `yMin (K0 i)` via `Finset.orderIsoOfFin` on the image of `yMin`!
  let ySet : Finset ℝ := Finset.univ.image (fun i : Fin m => yMin (K0 i))
  have hySet_card : ySet.card = m := by
    rw [Finset.card_image_of_injective _ hyMin_inj, Finset.card_fin]
  let eOrd : Fin m ≃o ySet := ySet.orderIsoOfFin hySet_card
  have hperm_exists : ∀ j : Fin m, ∃ i : Fin m, yMin (K0 i) = (eOrd j).1 := by
    intro j
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (eOrd j).2
    exact ⟨i, hi⟩
  choose perm hperm_eq using hperm_exists
  have hperm_inj : Function.Injective perm := by
    intro j₁ j₂ heq
    apply eOrd.injective
    apply Subtype.ext
    rw [← hperm_eq j₁, ← hperm_eq j₂, heq]
  have hperm_bij : Function.Bijective perm := (Finite.injective_iff_bijective).mp hperm_inj
  let permEquiv : Fin m ≃ Fin m := Equiv.ofBijective perm hperm_bij
  -- Periodic indexed family `K : ℤ → Set (ℝ × ℝ)` where `K (q * m + j) = shiftY (2π q) '' K0 (perm j)`!
  let K : ℤ → Set (ℝ × ℝ) := fun r =>
    let q : ℤ := r / (m : ℤ)
    let j : Fin m := ⟨(r % (m : ℤ)).toNat, by
      have hmZ : (0 : ℤ) < (m : ℤ) := by exact_mod_cast hm
      have hmod := Int.emod_lt_of_pos r hmZ
      have hnn := Int.emod_nonneg r hmZ.ne'
      omega⟩
    shiftY (2 * Real.pi * (q : ℝ)) '' K0 (perm j)
  have hK_shift : ∀ r : ℤ, K (r + (m : ℤ)) = shiftY (2 * Real.pi) '' K r := by
    intro r
    have hmZ : (0 : ℤ) < (m : ℤ) := by exact_mod_cast hm
    have hdiv : (r + (m : ℤ)) / (m : ℤ) = r / (m : ℤ) + 1 := by
      rw [Int.add_ediv_of_dvd_right (dvd_refl _), Int.ediv_self hmZ.ne']
    have hmod : (r + (m : ℤ)) % (m : ℤ) = r % (m : ℤ) := Int.add_emod_right r (m : ℤ)
    dsimp only [K]
    rw [hdiv]
    have hfin : (⟨((r + (m : ℤ)) % (m : ℤ)).toNat, by
        have := Int.emod_lt_of_pos (r + (m : ℤ)) hmZ
        have := Int.emod_nonneg (r + (m : ℤ)) hmZ.ne'; omega⟩ : Fin m) =
      ⟨(r % (m : ℤ)).toNat, by
        have := Int.emod_lt_of_pos r hmZ
        have := Int.emod_nonneg r hmZ.ne'; omega⟩ := by
      ext; simp [hmod]
    rw [hfin]
    ext p
    simp only [Set.mem_image, shiftY]
    constructor
    · rintro ⟨w, hw, rfl⟩
      refine ⟨(w.1, w.2 + 2 * Real.pi * (((r / (m : ℤ)) : ℤ) : ℝ)), ⟨w, hw, rfl⟩, ?_⟩
      ext <;> simp; push_cast; ring
    · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
      refine ⟨w, hw, ?_⟩
      ext <;> simp; push_cast; ring
  have hK_props : ∀ r : ℤ, IsCompact (K r) ∧ IsConnected (K r) ∧
      (∀ p ∈ K r, 0 ≤ p.1 ∧ p.1 ≤ l) ∧ (∃ y, (0, y) ∈ K r) ∧ (∃ y, (l, y) ∈ K r) := by
    intro r
    dsimp only [K]
    set q := r / (m : ℤ)
    set j : Fin m := ⟨(r % (m : ℤ)).toNat, by
      have hmZ : (0 : ℤ) < (m : ℤ) := by exact_mod_cast hm
      have := Int.emod_lt_of_pos r hmZ; have := Int.emod_nonneg r hmZ.ne'; omega⟩
    have hsh : Continuous (shiftY (2 * Real.pi * (q : ℝ))) := by unfold shiftY; fun_prop
    refine ⟨(hK0_comp (perm j)).image hsh, (hK0_conn (perm j)).image _ hsh.continuousOn,
      ?_, ?_, ?_⟩
    · rintro _ ⟨p, hp, rfl⟩; exact hK0_x (perm j) p hp
    · obtain ⟨y, hy⟩ := hK0_L (perm j); exact ⟨y + 2 * Real.pi * (q : ℝ), (0, y), hy, rfl⟩
    · obtain ⟨y, hy⟩ := hK0_R (perm j); exact ⟨y + 2 * Real.pi * (q : ℝ), (l, y), hy, rfl⟩
  have hK_disj : ∀ r₁ r₂ : ℤ, r₁ ≠ r₂ → Disjoint (K r₁) (K r₂) := by
    intro r₁ r₂ hne
    have hmZ : (0 : ℤ) < (m : ℤ) := by exact_mod_cast hm
    set q₁ := r₁ / (m : ℤ); set q₂ := r₂ / (m : ℤ)
    set j₁ : Fin m := ⟨(r₁ % (m : ℤ)).toNat, by
      have := Int.emod_lt_of_pos r₁ hmZ; have := Int.emod_nonneg r₁ hmZ.ne'; omega⟩
    set j₂ : Fin m := ⟨(r₂ % (m : ℤ)).toNat, by
      have := Int.emod_lt_of_pos r₂ hmZ; have := Int.emod_nonneg r₂ hmZ.ne'; omega⟩
    by_cases hj : j₁ = j₂
    · have hqne : q₁ ≠ q₂ := by
        intro hq
        have h1 : r₁ = (m : ℤ) * q₁ + r₁ % (m : ℤ) := (Int.mul_ediv_add_emod r₁ (m : ℤ)).symm
        have h2 : r₂ = (m : ℤ) * q₂ + r₂ % (m : ℤ) := (Int.mul_ediv_add_emod r₂ (m : ℤ)).symm
        have hmod1 : 0 ≤ r₁ % (m : ℤ) := Int.emod_nonneg r₁ hmZ.ne'
        have hmod2 : 0 ≤ r₂ % (m : ℤ) := Int.emod_nonneg r₂ hmZ.ne'
        have hmod_eq : r₁ % (m : ℤ) = r₂ % (m : ℤ) := by
          have : (r₁ % (m : ℤ)).toNat = (r₂ % (m : ℤ)).toNat := congrArg Fin.val hj
          omega
        exact hne (by rw [h1, h2, hq, hmod_eq])
      rw [Set.disjoint_left]
      rintro _ ⟨p₁, hp₁, rfl⟩ ⟨p₂, hp₂, heq⟩
      have h1 : p₁ = shiftY (2 * Real.pi * ((q₂ - q₁ : ℤ) : ℝ)) p₂ := by
        have hfst := congrArg Prod.fst heq
        have hsnd := congrArg Prod.snd heq
        dsimp only [shiftY] at hfst hsnd
        exact Prod.ext hfst.symm (by dsimp only [shiftY]; push_cast; linarith)
      have hp₂' : p₂ ∈ K0 (perm j₁) := hj ▸ hp₂
      exact Set.disjoint_left.mp (hK0_disj_self (perm j₁) (q₂ - q₁) (sub_ne_zero.mpr hqne.symm))
        hp₁ ⟨p₂, hp₂', h1.symm⟩
    · rw [Set.disjoint_left]
      rintro p ⟨p₁, hp₁, rfl⟩ ⟨p₂, hp₂, heq⟩
      have hu1 : expMap p₁ ∈ U (perm j₁) := by rw [← hK0_exp (perm j₁)]; exact ⟨p₁, hp₁, rfl⟩
      have hu2 : expMap p₂ ∈ U (perm j₂) := by rw [← hK0_exp (perm j₂)]; exact ⟨p₂, hp₂, rfl⟩
      have hexp_eq : expMap p₁ = expMap p₂ := by
        calc expMap p₁ = expMap (shiftY (2 * Real.pi * (q₁ : ℝ)) p₁) := (expMap_shiftY_two_pi p₁ q₁).symm
          _ = expMap (shiftY (2 * Real.pi * (q₂ : ℝ)) p₂) := congrArg expMap heq.symm
          _ = expMap p₂ := expMap_shiftY_two_pi p₂ q₂
      exact Set.disjoint_left.mp (hU_disj (perm j₁) (perm j₂) (fun h => hj (hperm_inj h)))
        hu1 (hexp_eq ▸ hu2)
  have hyMin_strict : StrictMono (fun r : ℤ => yMin (K r)) := by
    intro r₁ r₂ hlt
    have hmZ : (0 : ℤ) < (m : ℤ) := by exact_mod_cast hm
    set q₁ := r₁ / (m : ℤ); set q₂ := r₂ / (m : ℤ)
    set j₁ : Fin m := ⟨(r₁ % (m : ℤ)).toNat, by
      have := Int.emod_lt_of_pos r₁ hmZ; have := Int.emod_nonneg r₁ hmZ.ne'; omega⟩
    set j₂ : Fin m := ⟨(r₂ % (m : ℤ)).toNat, by
      have := Int.emod_lt_of_pos r₂ hmZ; have := Int.emod_nonneg r₂ hmZ.ne'; omega⟩
    have hy1 : yMin (K r₁) = yMin (K0 (perm j₁)) + 2 * Real.pi * (q₁ : ℝ) :=
      yMin_shiftY (hK0_comp (perm j₁)) (hK0_L (perm j₁)) _
    have hy2 : yMin (K r₂) = yMin (K0 (perm j₂)) + 2 * Real.pi * (q₂ : ℝ) :=
      yMin_shiftY (hK0_comp (perm j₂)) (hK0_L (perm j₂)) _
    dsimp only
    rw [hy1, hy2]
    have hqle : q₁ ≤ q₂ := Int.ediv_le_ediv hmZ hlt.le
    by_cases hqeq : q₁ = q₂
    · rw [hqeq]
      have h1 : r₁ = (m : ℤ) * q₁ + r₁ % (m : ℤ) := (Int.mul_ediv_add_emod r₁ (m : ℤ)).symm
      have h2 : r₂ = (m : ℤ) * q₂ + r₂ % (m : ℤ) := (Int.mul_ediv_add_emod r₂ (m : ℤ)).symm
      rw [hqeq] at h1
      have hmod_lt : r₁ % (m : ℤ) < r₂ % (m : ℤ) := by omega
      have hmod1 : 0 ≤ r₁ % (m : ℤ) := Int.emod_nonneg r₁ hmZ.ne'
      have hjlt : j₁ < j₂ := by
        change (r₁ % (m : ℤ)).toNat < (r₂ % (m : ℤ)).toNat; omega
      have hord : (eOrd j₁).1 < (eOrd j₂).1 := eOrd.strictMono hjlt
      rw [← hperm_eq j₁, ← hperm_eq j₂] at hord
      linarith
    · have hq_succ : (q₁ : ℝ) + 1 ≤ (q₂ : ℝ) := by exact_mod_cast (by omega : q₁ + 1 ≤ q₂)
      have hb1 := hK0_ymin2pi (perm j₁)
      have hb2 := hK0_ymin0 (perm j₂)
      nlinarith [Real.pi_pos]
  -- Step 3: Monotone `A r = AboveStrip l (K r)` and `B r = BelowStrip l (K r)`, disjoint slices `D r = A r \ A (r+1)`
  let A : ℤ → Set (ℝ × ℝ) := fun r => AboveStrip l (K r)
  let B : ℤ → Set (ℝ × ℝ) := fun r => BelowStrip l (K r)
  have hA_open : ∀ r : ℤ, IsOpen (A r) := fun r => isOpen_aboveStrip (hK_props r).1.isClosed
  have hB_open : ∀ r : ℤ, IsOpen (B r) := fun r => isOpen_belowStrip (hK_props r).1.isClosed
  have hA_anti : ∀ r₁ r₂ : ℤ, r₁ ≤ r₂ → A r₂ ⊆ A r₁ := by
    intro r₁ r₂ hle
    rcases eq_or_lt_of_le hle with rfl | hlt
    · exact Set.Subset.rfl
    · have hp1 := hK_props r₁; have hp2 := hK_props r₂
      exact aboveStrip_subset_of_yMin_lt hl_pos hp1.1 hp1.2.1 hp1.2.2.1 hp1.2.2.2.1
        hp2.1 hp2.2.1 hp2.2.2.1 hp2.2.2.2.1 hp2.2.2.2.2 (hK_disj r₁ r₂ hlt.ne) (hyMin_strict hlt)
  have hB_mono : ∀ r₁ r₂ : ℤ, r₁ ≤ r₂ → B r₁ ⊆ B r₂ := by
    intro r₁ r₂ hle
    rcases eq_or_lt_of_le hle with rfl | hlt
    · exact Set.Subset.rfl
    · have hp1 := hK_props r₁; have hp2 := hK_props r₂
      exact belowStrip_subset_of_yMin_lt hl_pos hp1.1 hp1.2.1 hp1.2.2.1 hp1.2.2.2.1 hp1.2.2.2.2
        hp2.1 hp2.2.1 hp2.2.2.1 hp2.2.2.2.1 hp2.2.2.2.2 (hK_disj r₁ r₂ hlt.ne) (hyMin_strict hlt)
  have hA_shift : ∀ r : ℤ, A (r + (m : ℤ)) = shiftY (2 * Real.pi) '' A r := fun r => by
    dsimp only [A]; rw [hK_shift r, aboveStrip_shiftY]
  have hA_shift_int : ∀ (r q : ℤ), A (r + q * (m : ℤ)) = shiftY (2 * Real.pi * (q : ℝ)) '' A r := by
    intro r q
    induction q using Int.induction_on with
    | zero => ext p; simp [shiftY]
    | succ k ih =>
      have heq : r + ((k : ℤ) + 1) * (m : ℤ) = (r + (k : ℤ) * (m : ℤ)) + (m : ℤ) := by ring
      rw [heq, hA_shift, ih]
      ext p; simp only [Set.mem_image, shiftY]; constructor
      · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩; refine ⟨w, hw, ?_⟩; ext <;> simp; push_cast; ring
      · rintro ⟨w, hw, rfl⟩; refine ⟨(w.1, w.2 + 2 * Real.pi * (k : ℝ)), ⟨w, hw, rfl⟩, ?_⟩
        ext <;> simp; push_cast; ring
    | pred k ih =>
      have heq : (r + (-(k : ℤ) - 1) * (m : ℤ)) + (m : ℤ) = r + (-(k : ℤ)) * (m : ℤ) := by ring
      have h1 : shiftY (2 * Real.pi) '' A (r + (-(k : ℤ) - 1) * (m : ℤ)) =
          shiftY (2 * Real.pi * ((-(k : ℤ) : ℤ) : ℝ)) '' A r := by
        rw [← hA_shift, heq, ih]
      ext p; constructor
      · intro hp
        have hmem : shiftY (2 * Real.pi) p ∈ shiftY (2 * Real.pi * ((-(k : ℤ) : ℤ) : ℝ)) '' A r := by
          rw [← h1]; exact ⟨p, hp, rfl⟩
        rcases hmem with ⟨w, hw, hw_eq⟩
        refine ⟨w, hw, ?_⟩
        have hfst := congrArg Prod.fst hw_eq; have hsnd := congrArg Prod.snd hw_eq
        dsimp only [shiftY] at hfst hsnd
        exact Prod.ext hfst (by dsimp only [shiftY]; push_cast at hsnd ⊢; linarith)
      · rintro ⟨w, hw, rfl⟩
        have hmem : shiftY (2 * Real.pi) (shiftY (2 * Real.pi * ((-(k : ℤ) - 1 : ℤ) : ℝ)) w) ∈
            shiftY (2 * Real.pi) '' A (r + (-(k : ℤ) - 1) * (m : ℤ)) := by
          rw [h1]; refine ⟨w, hw, ?_⟩; ext <;> simp [shiftY]; push_cast; ring
        rcases hmem with ⟨p', hp', hp'_eq⟩
        have hfst := congrArg Prod.fst hp'_eq; have hsnd := congrArg Prod.snd hp'_eq
        dsimp only [shiftY] at hfst hsnd
        have hpeq : shiftY (2 * Real.pi * ((-(k : ℤ) - 1 : ℤ) : ℝ)) w = p' :=
          Prod.ext hfst.symm (by dsimp only [shiftY]; linarith)
        rwa [hpeq]
  -- Every fundamental domain `F r := A r \ A (r + m)` is disjoint from all nonzero `2π ℤ`-shifts!
  have hfund_disj : ∀ (r q : ℤ), q ≠ 0 →
      Disjoint (A r \ A (r + (m : ℤ))) (shiftY (2 * Real.pi * (q : ℝ)) '' (A r \ A (r + (m : ℤ)))) := by
    intro r q hq
    rw [Set.disjoint_left]
    rintro p ⟨hpAr, hpnot⟩ ⟨p', ⟨hp'Ar, hp'not⟩, rfl⟩
    have hcases : 1 ≤ q ∨ q ≤ -1 := by omega
    rcases hcases with hpos | hneg
    · have hmem : shiftY (2 * Real.pi * (q : ℝ)) p' ∈ A (r + q * (m : ℤ)) := by
        rw [hA_shift_int]; exact ⟨p', hp'Ar, rfl⟩
      have hle : r + (m : ℤ) ≤ r + q * (m : ℤ) := by nlinarith
      exact hpnot (hA_anti _ _ hle hmem)
    · have hmem : p' ∈ A (r + (-q) * (m : ℤ)) := by
        rw [hA_shift_int]
        refine ⟨shiftY (2 * Real.pi * (q : ℝ)) p', hpAr, ?_⟩
        ext <;> simp [shiftY]
      have hle : r + (m : ℤ) ≤ r + (-q) * (m : ℤ) := by nlinarith
      exact hp'not (hA_anti _ _ hle hmem)
  -- Slice and 2D volume bounds for any measurable `E ⊆ A r \ A (r + m)`!
  have hfund_slice : ∀ (r : ℤ) (x : ℝ),
      volume {y : ℝ | (x, y) ∈ A r \ A (r + (m : ℤ))} ≤ ENNReal.ofReal (2 * Real.pi) := by
    intro r x
    have hmeas : MeasurableSet {y : ℝ | (x, y) ∈ A r \ A (r + (m : ℤ))} :=
      ((hA_open r).measurableSet.diff (hA_open (r + (m : ℤ))).measurableSet).preimage
        (measurable_const.prodMk measurable_id)
    refine volume_le_two_pi_of_disjoint_shifts hmeas fun q hq => ?_
    rw [Set.disjoint_left]
    rintro y hy ⟨y', hy', rfl⟩
    exact Set.disjoint_left.mp (hfund_disj r q hq) hy ⟨(x, y'), hy', rfl⟩
  have hfund_area : ∀ r : ℤ, volume (A r \ A (r + (m : ℤ))) ≤ ENNReal.ofReal (2 * Real.pi * l) := by
    intro r
    have hmeas : MeasurableSet (A r \ A (r + (m : ℤ))) :=
      (hA_open r).measurableSet.diff (hA_open (r + (m : ℤ))).measurableSet
    rw [Measure.volume_eq_prod, Measure.prod_apply hmeas]
    have hzero : ∀ x ∉ Set.Ioo (0 : ℝ) l, volume (Prod.mk x ⁻¹' (A r \ A (r + (m : ℤ)))) = 0 := by
      intro x hx
      have hemp : Prod.mk x ⁻¹' (A r \ A (r + (m : ℤ))) = ∅ := by
        ext y; simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
        intro hmem; exact hx hmem.1.1.1
      rw [hemp, measure_empty]
    calc ∫⁻ x, volume (Prod.mk x ⁻¹' (A r \ A (r + (m : ℤ))))
        ≤ ∫⁻ x, (Set.Ioo (0 : ℝ) l).indicator (fun _ => ENNReal.ofReal (2 * Real.pi)) x := by
          refine lintegral_mono fun x => ?_
          by_cases hx : x ∈ Set.Ioo (0 : ℝ) l
          · rw [Set.indicator_of_mem hx]; exact hfund_slice r x
          · rw [Set.indicator_of_notMem hx, hzero x hx]
      _ = ENNReal.ofReal (2 * Real.pi) * volume (Set.Ioo (0 : ℝ) l) :=
          lintegral_indicator_const measurableSet_Ioo _
      _ = ENNReal.ofReal (2 * Real.pi * l) := by
          rw [Real.volume_Ioo, sub_zero, ← ENNReal.ofReal_mul (by positivity)]
  -- Step 4: Greedy block partition on `v r := (volume (A r \ A (r + 1))).toReal` for `r < m`!
  let D (r : ℕ) : Set (ℝ × ℝ) := A (r : ℤ) \ A ((r + 1 : ℕ) : ℤ)
  let v (r : ℕ) : ℝ := (volume (D r)).toReal
  have hD_meas : ∀ r : ℕ, MeasurableSet (D r) := fun r =>
    (hA_open (r : ℤ)).measurableSet.diff (hA_open ((r + 1 : ℕ) : ℤ)).measurableSet
  have hD_disj : Pairwise (Function.onFun Disjoint D) := by
    intro r₁ r₂ hne
    rw [Function.onFun, Set.disjoint_left]
    intro p hp1 hp2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hp1.2 (hA_anti _ _ (by omega : ((r₁ + 1 : ℕ) : ℤ) ≤ (r₂ : ℤ)) hp2.1)
    · exact hp2.2 (hA_anti _ _ (by omega : ((r₂ + 1 : ℕ) : ℤ) ≤ (r₁ : ℤ)) hp1.1)
  have hD_sub_fund : ∀ r < m, D r ⊆ A 0 \ A (m : ℤ) := by
    intro r hr p hp
    exact ⟨hA_anti 0 (r : ℤ) (by omega) hp.1,
      fun hmem => hp.2 (hA_anti ((r + 1 : ℕ) : ℤ) (m : ℤ) (by omega) hmem)⟩
  have hD_union_sub : (⋃ r ∈ Finset.range m, D r) ⊆ A 0 \ A (m : ℤ) := by
    intro p hp; rcases Set.mem_iUnion₂.mp hp with ⟨r, hr, hpr⟩
    exact hD_sub_fund r (Finset.mem_range.mp hr) hpr
  have hD_sum_le : ∑ r ∈ Finset.range m, v r ≤ 2 * Real.pi * l := by
    have hfin : ∀ r ∈ Finset.range m, volume (D r) ≠ ⊤ := fun r hr =>
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top
        ((measure_mono (hD_sub_fund r (Finset.mem_range.mp hr))).trans (by simpa using hfund_area 0))
    have hsum_enn : ∑ r ∈ Finset.range m, volume (D r) ≤ ENNReal.ofReal (2 * Real.pi * l) := by
      rw [← measure_biUnion_finset (fun r₁ _ r₂ _ hne => hD_disj hne) (fun r _ => hD_meas r)]
      exact (measure_mono hD_union_sub).trans (by simpa using hfund_area 0)
    have hrew : ∑ r ∈ Finset.range m, v r = (∑ r ∈ Finset.range m, volume (D r)).toReal := by
      dsimp [v]; rw [ENNReal.toReal_sum hfin]
    rw [hrew]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hsum_enn).trans_eq
      (ENNReal.toReal_ofReal (by positivity))
  obtain ⟨N, a, b, hN1, hNle, ha0, hblast, hab, hstep, hblk_sum⟩ :=
    exists_greedy_partition m hm v (fun _ _ => ENNReal.toReal_nonneg) (by positivity) hD_sum_le
  -- Step 5: Define `W s := A (a s) ∩ B (b s + m)` for `s : Fin N`!
  let W : Fin N → Set (ℝ × ℝ) := fun s => A (a s : ℤ) ∩ B ((b s : ℤ) + (m : ℤ))
  -- Compute vertical bounds `M s ≥ 1` for each `W s`
  have hM_exists : ∀ s : Fin N, ∃ M : ℝ, 1 ≤ M ∧ W s ⊆ Set.Ioo 0 l ×ˢ Set.Ioo (-M) M := by
    intro s
    have hKa := hK_props (a s : ℤ)
    have hKb := hK_props ((b s : ℤ) + (m : ℤ))
    obtain ⟨q_lo, _, hq_lo⟩ := hKa.1.exists_isMinOn hKa.2.1.nonempty continuous_snd.continuousOn
    obtain ⟨q_hi, _, hq_hi⟩ := hKb.1.exists_isMaxOn hKb.2.1.nonempty continuous_snd.continuousOn
    set Ms : ℝ := max 1 (max |q_lo.2| |q_hi.2| + 1)
    refine ⟨Ms, le_max_left _ _, ?_⟩
    rintro p ⟨hpA, hpB⟩
    have hge : q_lo.2 ≤ p.2 := aboveStrip_y_ge hl_pos hKa.1 hKa.2.1 hKa.2.2.1 hKa.2.2.2.1 hKa.2.2.2.2
      (fun q hq => hq_lo hq) hpA
    have hle : p.2 ≤ q_hi.2 := belowStrip_y_le hl_pos hKb.1 hKb.2.1 hKb.2.2.1 hKb.2.2.2.1 hKb.2.2.2.2
      (fun q hq => hq_hi hq) hpB
    have h1 : |q_lo.2| + 1 ≤ Ms := by
      linarith [le_max_left |q_lo.2| |q_hi.2|, le_max_right (1 : ℝ) (max |q_lo.2| |q_hi.2| + 1)]
    have h2 : |q_hi.2| + 1 ≤ Ms := by
      linarith [le_max_right |q_lo.2| |q_hi.2|, le_max_right (1 : ℝ) (max |q_lo.2| |q_hi.2| + 1)]
    exact ⟨hpA.1.1, by linarith [neg_le_abs q_lo.2], by linarith [le_abs_self q_hi.2]⟩
  choose M hM1 hW_sub using hM_exists
  -- Cover `W s ⊆ F_s ∪ G_s` where `F_s = A (a s) \ A (a s + m)` and `G_s = shiftY (2π) '' (A (a s) \ A (b s))`!
  have hW_cover : ∀ s : Fin N,
      W s ⊆ (A (a s : ℤ) \ A ((a s : ℤ) + (m : ℤ))) ∪
        (shiftY (2 * Real.pi) '' (A (a s : ℤ) \ A (b s : ℤ))) := by
    intro s p ⟨hpA, hpB⟩
    have hp_notB : p ∉ A ((b s : ℤ) + (m : ℤ)) := by
      have hKb := hK_props ((b s : ℤ) + (m : ℤ))
      exact Set.disjoint_left.mp (disjoint_belowStrip_aboveStrip hl_pos hKb.1 hKb.2.1 hKb.2.2.1
        hKb.2.2.2.1 hKb.2.2.2.2) hpB
    by_cases hmid : p ∈ A ((a s : ℤ) + (m : ℤ))
    · right
      rw [hA_shift] at hmid
      rcases hmid with ⟨p', hp'A, rfl⟩
      refine ⟨p', ⟨hp'A, fun hp'b => hp_notB ?_⟩, rfl⟩
      rw [hA_shift]; exact ⟨p', hp'b, rfl⟩
    · exact Or.inl ⟨hpA, hmid⟩
  -- Every block `s` has slice measure ≤ 4π, integral ≤ 2π l + 1, and ≤ 2 lifts per point!
  have hW_slice : ∀ s : Fin N, ∀ x ∈ Set.Ioo (0 : ℝ) l,
      volume {y : ℝ | (x, y) ∈ W s} ≤ ENNReal.ofReal (4 * Real.pi) := by
    intro s x _
    have hsub : {y : ℝ | (x, y) ∈ W s} ⊆
        {y : ℝ | (x, y) ∈ A (a s : ℤ) \ A ((a s : ℤ) + (m : ℤ))} ∪
        {y : ℝ | (x, y) ∈ shiftY (2 * Real.pi) '' (A (a s : ℤ) \ A (b s : ℤ))} :=
      fun y hy => hW_cover s hy
    have h2sub : {y : ℝ | (x, y) ∈ shiftY (2 * Real.pi) '' (A (a s : ℤ) \ A (b s : ℤ))} ⊆
        (fun y => y + (-2 * Real.pi)) ⁻¹' {y : ℝ | (x, y) ∈ A (a s : ℤ) \ A ((a s : ℤ) + (m : ℤ))} := by
      rintro y ⟨⟨x', y'⟩, ⟨h1, h2⟩, heq⟩
      simp only [shiftY, Prod.mk.injEq] at heq
      obtain ⟨rfl, rfl⟩ := heq
      have hbm : (b s : ℤ) ≤ (a s : ℤ) + (m : ℤ) := by have := (hab s.1 s.2).2; omega
      have hy_eq : y' + 2 * Real.pi + -2 * Real.pi = y' := by ring
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, hy_eq]
      exact ⟨h1, fun hm' => h2 (hA_anti _ _ hbm hm')⟩
    calc volume {y : ℝ | (x, y) ∈ W s}
        ≤ volume {y : ℝ | (x, y) ∈ A (a s : ℤ) \ A ((a s : ℤ) + (m : ℤ))} +
          volume {y : ℝ | (x, y) ∈ shiftY (2 * Real.pi) '' (A (a s : ℤ) \ A (b s : ℤ))} :=
            (measure_mono hsub).trans (measure_union_le _ _)
      _ ≤ ENNReal.ofReal (2 * Real.pi) +
          volume ((fun y => y + (-2 * Real.pi)) ⁻¹' {y : ℝ | (x, y) ∈ A (a s : ℤ) \ A ((a s : ℤ) + (m : ℤ))}) := by
            exact add_le_add (hfund_slice _ x) (measure_mono h2sub)
      _ = ENNReal.ofReal (2 * Real.pi) + volume {y : ℝ | (x, y) ∈ A (a s : ℤ) \ A ((a s : ℤ) + (m : ℤ))} := by
            rw [measure_preimage_add_right]
      _ ≤ ENNReal.ofReal (2 * Real.pi) + ENNReal.ofReal (2 * Real.pi) := by
            exact add_le_add le_rfl (hfund_slice _ x)
      _ = ENNReal.ofReal (4 * Real.pi) := by
            rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; ring_nf
  have hW_int : ∀ s : Fin N,
      ∫ x in (0 : ℝ)..l, (volume {y : ℝ | (x, y) ∈ W s}).toReal ≤ 2 * Real.pi * l + 1 := by
    intro s
    have hW_meas : MeasurableSet (W s) :=
      ((hA_open _).inter (hB_open _)).measurableSet
    -- Bound `volume (W s) ≤ ENNReal.ofReal (2π l + 1)`
    have hGs_vol : volume (shiftY (2 * Real.pi) '' (A (a s : ℤ) \ A (b s : ℤ))) ≤ ENNReal.ofReal 1 := by
      have hsh_eq : shiftY (2 * Real.pi) '' (A (a s : ℤ) \ A (b s : ℤ)) =
          (fun p : ℝ × ℝ => p + (0, -2 * Real.pi)) ⁻¹' (A (a s : ℤ) \ A (b s : ℤ)) := by
        ext ⟨x, y⟩; simp only [Set.mem_image, Set.mem_preimage, shiftY, Prod.mk_add_mk, add_zero]
        constructor
        · rintro ⟨⟨x', y'⟩, hp', heq⟩
          simp only [Prod.mk.injEq] at heq; obtain ⟨rfl, rfl⟩ := heq
          simpa [add_assoc] using hp'
        · intro hp
          refine ⟨(x, y + -2 * Real.pi), hp, ?_⟩
          ext <;> simp
      rw [hsh_eq, measure_preimage_add_right]
      have htel : A (a s : ℤ) \ A (b s : ℤ) ⊆ ⋃ r ∈ Finset.Ico (a s) (b s), D r := by
        intro p ⟨hpA, hpnotB⟩
        -- Smallest `r ≥ a s` with `p ∉ A (r + 1)`
        have hab_le : a s ≤ b s := (hab s.1 s.2).1
        have hex : ∃ d : ℕ, p ∉ A ((a s + d : ℕ) : ℤ) := ⟨b s - a s, by
          have : a s + (b s - a s) = b s := Nat.add_sub_cancel' hab_le
          rwa [this]⟩
        set d := Nat.find hex
        have hd_pos : 0 < d := by
          by_contra h0; have hd0 : d = 0 := Nat.eq_zero_of_not_pos h0
          have hspec : p ∉ A ((a s + d : ℕ) : ℤ) := Nat.find_spec hex
          rw [hd0, add_zero] at hspec; exact hspec hpA
        have hd_le : d ≤ b s - a s := Nat.find_min' hex (by
          have : a s + (b s - a s) = b s := Nat.add_sub_cancel' hab_le; rwa [this])
        have hprev : p ∈ A ((a s + (d - 1) : ℕ) : ℤ) := by
          by_contra hnot; exact Nat.find_min hex (by omega : d - 1 < d) hnot
        have hnext : p ∉ A (((a s + (d - 1)) + 1 : ℕ) : ℤ) := by
          have : a s + (d - 1) + 1 = a s + d := by omega
          rw [this]; exact Nat.find_spec hex
        exact Set.mem_biUnion (Finset.mem_Ico.mpr ⟨by omega, by omega⟩) ⟨hprev, hnext⟩
      have hfin : ∀ r ∈ Finset.Ico (a s) (b s), volume (D r) ≠ ⊤ := fun r hr => by
        have hrm : r < m := lt_of_lt_of_le (Finset.mem_Ico.mp hr).2 (hab s.1 s.2).2.le
        exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top
          ((measure_mono (hD_sub_fund r hrm)).trans (by simpa using hfund_area 0))
      calc volume (A (a s : ℤ) \ A (b s : ℤ))
          ≤ volume (⋃ r ∈ Finset.Ico (a s) (b s), D r) := measure_mono htel
        _ = ∑ r ∈ Finset.Ico (a s) (b s), volume (D r) :=
            measure_biUnion_finset (fun r₁ _ r₂ _ hne => hD_disj hne) (fun r _ => hD_meas r)
        _ = ENNReal.ofReal (∑ r ∈ Finset.Ico (a s) (b s), v r) := by
            rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => ENNReal.toReal_nonneg)]
            refine Finset.sum_congr rfl fun r hr => (ENNReal.ofReal_toReal (hfin r hr)).symm
        _ ≤ ENNReal.ofReal 1 := ENNReal.ofReal_le_ofReal (hblk_sum s.1 s.2)
    have hWs_vol : volume (W s) ≤ ENNReal.ofReal (2 * Real.pi * l + 1) := by
      calc volume (W s)
          ≤ volume (A (a s : ℤ) \ A ((a s : ℤ) + (m : ℤ))) +
            volume (shiftY (2 * Real.pi) '' (A (a s : ℤ) \ A (b s : ℤ))) :=
              (measure_mono (hW_cover s)).trans (measure_union_le _ _)
        _ ≤ ENNReal.ofReal (2 * Real.pi * l) + ENNReal.ofReal 1 := by
              exact add_le_add (hfund_area (a s : ℤ)) hGs_vol
        _ = ENNReal.ofReal (2 * Real.pi * l + 1) :=
              (ENNReal.ofReal_add (by positivity) zero_le_one).symm
    -- Convert 2D measure bound via Tonelli into Bochner integral over `(0, l)`
    have hton : ∫⁻ x in Set.Ioo (0 : ℝ) l, volume {y : ℝ | (x, y) ∈ W s} ≤
        ENNReal.ofReal (2 * Real.pi * l + 1) := by
      have hle_all : ∫⁻ x in Set.Ioo (0 : ℝ) l, volume {y : ℝ | (x, y) ∈ W s} ≤
          ∫⁻ x : ℝ, volume (Prod.mk x ⁻¹' W s) :=
        setLIntegral_le_lintegral _ _
      rw [← Measure.prod_apply hW_meas, ← Measure.volume_eq_prod] at hle_all
      exact hle_all.trans hWs_vol
    rw [intervalIntegral.integral_of_le hl_pos.le, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    have hmeas_f : Measurable (fun x : ℝ => volume {y : ℝ | (x, y) ∈ W s}) :=
      measurable_measure_prodMk_left hW_meas
    have hfin_ae : ∀ᵐ x ∂(volume.restrict (Set.Ioo (0 : ℝ) l)), volume {y : ℝ | (x, y) ∈ W s} < ⊤ := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      exact (hW_slice s x hx).trans_lt ENNReal.ofReal_lt_top
    have hboch := integral_toReal hmeas_f.aemeasurable hfin_ae
    rw [hboch]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hton).trans_eq
      (ENNReal.toReal_ofReal (by positivity))
  -- At most 2 integer lifts in `W s` for any `(x, y)`
  have hW_two : ∀ s : Fin N, ∀ x ∈ Set.Ioo (0 : ℝ) l, ∀ y : ℝ,
      ∃ q₁ q₂ : ℤ, ∀ q : ℤ, (x, y + 2 * Real.pi * (q : ℝ)) ∈ W s → q = q₁ ∨ q = q₂ := by
    intro s x _ y
    let S1 : Set ℤ := {q : ℤ | (x, y + 2 * Real.pi * (q : ℝ)) ∈ A (a s : ℤ) \ A ((a s : ℤ) + (m : ℤ))}
    let S2 : Set ℤ := {q : ℤ | (x, y + 2 * Real.pi * (q : ℝ)) ∈ shiftY (2 * Real.pi) '' (A (a s : ℤ) \ A (b s : ℤ))}
    have hS1_sub : S1.Subsingleton := by
      intro q₁ hq₁ q₂ hq₂
      by_contra hne
      have hsh : (x, y + 2 * Real.pi * (q₁ : ℝ)) ∈
          shiftY (2 * Real.pi * ((q₁ - q₂ : ℤ) : ℝ)) '' (A (a s : ℤ) \ A ((a s : ℤ) + (m : ℤ))) := by
        refine ⟨(x, y + 2 * Real.pi * (q₂ : ℝ)), hq₂, ?_⟩
        ext <;> simp [shiftY]; push_cast; ring
      exact Set.disjoint_left.mp (hfund_disj (a s : ℤ) (q₁ - q₂) (sub_ne_zero.mpr hne)) hq₁ hsh
    have hS2_sub : S2.Subsingleton := by
      intro q₁ hq₁ q₂ hq₂
      by_contra hne
      have hbm : (b s : ℤ) ≤ (a s : ℤ) + (m : ℤ) := by have := (hab s.1 s.2).2; omega
      have h1 : (x, y + 2 * Real.pi * ((q₁ - 1 : ℤ) : ℝ)) ∈ A (a s : ℤ) \ A ((a s : ℤ) + (m : ℤ)) := by
        rcases hq₁ with ⟨⟨x', y'⟩, ⟨hA1, hnotB1⟩, heq⟩
        simp only [shiftY, Prod.mk.injEq] at heq; obtain ⟨rfl, hy'⟩ := heq
        have hy_eq : y' = y + 2 * Real.pi * ((q₁ - 1 : ℤ) : ℝ) := by push_cast; linarith
        rw [← hy_eq]; exact ⟨hA1, fun hm' => hnotB1 (hA_anti _ _ hbm hm')⟩
      have h2 : (x, y + 2 * Real.pi * ((q₂ - 1 : ℤ) : ℝ)) ∈ A (a s : ℤ) \ A ((a s : ℤ) + (m : ℤ)) := by
        rcases hq₂ with ⟨⟨x', y'⟩, ⟨hA2, hnotB2⟩, heq⟩
        simp only [shiftY, Prod.mk.injEq] at heq; obtain ⟨rfl, hy'⟩ := heq
        have hy_eq : y' = y + 2 * Real.pi * ((q₂ - 1 : ℤ) : ℝ) := by push_cast; linarith
        rw [← hy_eq]; exact ⟨hA2, fun hm' => hnotB2 (hA_anti _ _ hbm hm')⟩
      have hsh : (x, y + 2 * Real.pi * ((q₁ - 1 : ℤ) : ℝ)) ∈
          shiftY (2 * Real.pi * ((q₁ - q₂ : ℤ) : ℝ)) '' (A (a s : ℤ) \ A ((a s : ℤ) + (m : ℤ))) := by
        refine ⟨(x, y + 2 * Real.pi * ((q₂ - 1 : ℤ) : ℝ)), h2, ?_⟩
        ext <;> simp [shiftY]; push_cast; ring
      exact Set.disjoint_left.mp (hfund_disj (a s : ℤ) (q₁ - q₂) (sub_ne_zero.mpr hne)) h1 hsh
    let q₁ : ℤ := if h : S1.Nonempty then h.choose else 0
    let q₂ : ℤ := if h : S2.Nonempty then h.choose else 0
    refine ⟨q₁, q₂, fun q hq => ?_⟩
    rcases hW_cover s hq with h1 | h2
    · left
      have hne1 : S1.Nonempty := ⟨q, h1⟩
      dsimp [q₁]; rw [dite_eq_left hne1]; exact hS1_sub h1 hne1.choose_spec
    · right
      have hne2 : S2.Nonempty := ⟨q, h2⟩
      dsimp [q₂]; rw [dite_eq_left hne2]; exact hS2_sub h2 hne2.choose_spec
  -- Step 6: Block assignment `block : Fin m → Fin N` (`a (block i) ≤ permEquiv.symm i ≤ b (block i)`)
  have hblock_exists : ∀ j : Fin m, ∃ s : Fin N, a s ≤ j.1 ∧ j.1 ≤ b s := by
    -- By induction on `s` from `0` to `N - 1`, `[a 0, b (N-1)] = [0, m-1]` is covered by `⋃ s < N, [a s, b s]`!
    have hcov : ∀ n : ℕ, n < N → ∀ k ≤ b n, ∃ s : Fin N, a s ≤ k ∧ k ≤ b s := by
      intro n
      induction n with
      | zero =>
        intro h0 k hk
        exact ⟨⟨0, h0⟩, by rw [ha0]; exact Nat.zero_le k, hk⟩
      | succ n ih =>
        intro hn k hk
        by_cases hle : k ≤ b n
        · exact ih (by omega) k hle
        · refine ⟨⟨n + 1, hn⟩, ?_, hk⟩
          rw [hstep n hn]; omega
    intro j
    exact hcov (N - 1) (by omega) j.1 (by rw [hblast]; omega)
  choose blockJ hblockJ_lo hblockJ_hi using hblock_exists
  let block : Fin m → Fin N := fun i => blockJ (permEquiv.symm i)
  -- Step 7: Path capture property!
  have hcapture : ∀ i : Fin m, ∀ (γ : ℝ → ℂ) (t₁ t₂ : ℝ), t₁ < t₂ → ContinuousOn γ (Set.Icc t₁ t₂) →
      ‖γ t₁‖ = 1 → ‖γ t₂‖ = Real.exp l →
      (∀ t ∈ Set.Ioo t₁ t₂, 1 < ‖γ t‖ ∧ ‖γ t‖ < Real.exp l) →
      Disjoint (U i) (γ '' Set.Icc t₁ t₂) →
      ∃ Γ : ℝ → ℝ × ℝ, ContinuousOn Γ (Set.Icc t₁ t₂) ∧
        (∀ t ∈ Set.Icc t₁ t₂, expMap (Γ t) = γ t) ∧
        (∀ t ∈ Set.Ioo t₁ t₂, Γ t ∈ W (block i)) := by
    intro i γ t₁ t₂ htlt hγ_cont hγ1 hγ2 hγ_int hγ_disj
    have hγ_ne : ∀ t ∈ Set.Icc t₁ t₂, γ t ≠ 0 := by
      intro t ht
      by_cases h1 : t = t₁
      · rw [h1]; intro h0; rw [h0, norm_zero] at hγ1; norm_num at hγ1
      · by_cases h2 : t = t₂
        · rw [h2]; intro h0; rw [h0, norm_zero] at hγ2; linarith [Real.exp_pos l]
        · have hlt := (hγ_int t ⟨lt_of_le_of_ne ht.1 (Ne.symm h1), lt_of_le_of_ne ht.2 h2⟩).1
          intro h0; rw [h0, norm_zero] at hlt; linarith
    obtain ⟨p0, hp0⟩ := exists_expMap_eq (hγ_ne t₁ ⟨le_rfl, htlt.le⟩)
    obtain ⟨Γ₀, hΓ₀_cont, _, hΓ₀_exp⟩ := lift_continuous_path htlt.le hγ_cont hγ_ne hp0
    set j : Fin m := permEquiv.symm i
    have hperm_j : perm j = i := permEquiv.apply_symm_apply i
    have hK_j_eq : K (j.1 : ℤ) = K0 i := by
      dsimp only [K]
      have hmZ : (0 : ℤ) < (m : ℤ) := by exact_mod_cast hm
      have hdiv : ((j.1 : ℤ)) / (m : ℤ) = 0 := Int.ediv_eq_zero_of_lt (by omega) (by exact_mod_cast j.2)
      have hmod : ((j.1 : ℤ)) % (m : ℤ) = (j.1 : ℤ) := Int.emod_eq_of_lt (by omega) (by exact_mod_cast j.2)
      have hfin : (⟨(((j.1 : ℤ)) % (m : ℤ)).toNat, by
          have := Int.emod_lt_of_pos (j.1 : ℤ) hmZ
          have := Int.emod_nonneg (j.1 : ℤ) hmZ.ne'; omega⟩ : Fin m) = j := by
        ext; simp [hmod]
      rw [hdiv, hfin, hperm_j]; ext p; simp [shiftY]
    -- `G₀ := Γ₀ '' Icc t₁ t₂` is a compact connected crossing of `[0, l] × ℝ` disjoint from all shifts `K (j + q m)`
    let G₀ : Set (ℝ × ℝ) := Γ₀ '' Set.Icc t₁ t₂
    have hG₀_comp : IsCompact G₀ := isCompact_Icc.image_of_continuousOn hΓ₀_cont
    have hG₀_conn : IsConnected G₀ := (isConnected_Icc htlt.le).image _ hΓ₀_cont
    have hG₀_x : ∀ p ∈ G₀, 0 ≤ p.1 ∧ p.1 ≤ l := by
      rintro _ ⟨t, ht, rfl⟩
      have hnorm : Real.exp (Γ₀ t).1 = ‖γ t‖ := by rw [← norm_expMap, hΓ₀_exp t ht]
      by_cases h1 : t = t₁
      · subst h1
        have hx0 : (Γ₀ t).1 = 0 := Real.exp_injective (by rw [Real.exp_zero, hnorm, hγ1])
        rw [hx0]; exact ⟨le_rfl, hl_pos.le⟩
      · by_cases h2 : t = t₂
        · subst h2
          have hxl : (Γ₀ t).1 = l := Real.exp_injective (by rw [hnorm, hγ2])
          rw [hxl]; exact ⟨hl_pos.le, le_rfl⟩
        · have hi := hγ_int t ⟨lt_of_le_of_ne ht.1 (Ne.symm h1), lt_of_le_of_ne ht.2 h2⟩
          exact ⟨by rw [← Real.exp_le_exp, Real.exp_zero, hnorm]; exact hi.1.le,
            by rw [← Real.exp_le_exp, hnorm]; exact hi.2.le⟩
    have hG₀_L : ∃ y, (0, y) ∈ G₀ := by
      have hx0 : (Γ₀ t₁).1 = 0 := Real.exp_injective
        (by rw [Real.exp_zero, ← norm_expMap, hΓ₀_exp t₁ ⟨le_rfl, htlt.le⟩, hγ1])
      exact ⟨(Γ₀ t₁).2, t₁, ⟨le_rfl, htlt.le⟩, Prod.ext hx0 rfl⟩
    have hG₀_R : ∃ y, (l, y) ∈ G₀ := by
      have hxl : (Γ₀ t₂).1 = l := Real.exp_injective
        (by rw [← norm_expMap, hΓ₀_exp t₂ ⟨htlt.le, le_rfl⟩, hγ2])
      exact ⟨(Γ₀ t₂).2, t₂, ⟨htlt.le, le_rfl⟩, Prod.ext hxl rfl⟩
    -- Shift `Γ₀` by `q₀ * 2π` so that `yMin (K j) < yMin G < yMin (K (j + m))`!
    set q₀ : ℤ := -⌊(yMin G₀ - yMin (K (j.1 : ℤ))) / (2 * Real.pi)⌋
    let Γ : ℝ → ℝ × ℝ := fun t => shiftY (2 * Real.pi * (q₀ : ℝ)) (Γ₀ t)
    let G : Set (ℝ × ℝ) := Γ '' Set.Icc t₁ t₂
    have hG_eq : G = shiftY (2 * Real.pi * (q₀ : ℝ)) '' G₀ := by
      ext p; simp [G, G₀, Γ]
    have hsh_cont : Continuous (shiftY (2 * Real.pi * (q₀ : ℝ))) := by unfold shiftY; fun_prop
    have hG_comp : IsCompact G := hG_eq ▸ hG₀_comp.image hsh_cont
    have hG_conn : IsConnected G := hG_eq ▸ hG₀_conn.image _ hsh_cont.continuousOn
    have hG_x : ∀ p ∈ G, 0 ≤ p.1 ∧ p.1 ≤ l := by
      rw [hG_eq]; rintro _ ⟨p, hp, rfl⟩; exact hG₀_x p hp
    have hG_L : ∃ y, (0, y) ∈ G := by
      rw [hG_eq]; obtain ⟨y, hy⟩ := hG₀_L; exact ⟨y + 2 * Real.pi * (q₀ : ℝ), (0, y), hy, rfl⟩
    have hG_R : ∃ y, (l, y) ∈ G := by
      rw [hG_eq]; obtain ⟨y, hy⟩ := hG₀_R; exact ⟨y + 2 * Real.pi * (q₀ : ℝ), (l, y), hy, rfl⟩
    have hΓ_exp : ∀ t ∈ Set.Icc t₁ t₂, expMap (Γ t) = γ t := fun t ht => by
      dsimp [Γ]; rw [expMap_shiftY_two_pi, hΓ₀_exp t ht]
    have hG_disj_K : ∀ q : ℤ, Disjoint G (K ((j.1 : ℤ) + q * (m : ℤ))) := by
      intro q
      rw [Set.disjoint_left]
      rintro _ ⟨t, ht, rfl⟩ hpK
      have hmemU : expMap (Γ t) ∈ U i := by
        have hmem_pre : Γ t ∈ expMap ⁻¹' U i := by
          rw [hK0_pre i]
          have hKq : K ((j.1 : ℤ) + q * (m : ℤ)) = shiftY (2 * Real.pi * (q : ℝ)) '' K0 i := by
            dsimp only [K]
            have hmZ : (0 : ℤ) < (m : ℤ) := by exact_mod_cast hm
            have hdiv : ((j.1 : ℤ) + q * (m : ℤ)) / (m : ℤ) = q := by
              rw [Int.add_mul_ediv_right _ _ hmZ.ne', Int.ediv_eq_zero_of_lt (by omega) (by exact_mod_cast j.2), zero_add]
            have hmod : ((j.1 : ℤ) + q * (m : ℤ)) % (m : ℤ) = (j.1 : ℤ) := by
              rw [Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by omega) (by exact_mod_cast j.2)]
            have hfin : (⟨(((j.1 : ℤ) + q * (m : ℤ)) % (m : ℤ)).toNat, by
                have := Int.emod_lt_of_pos ((j.1 : ℤ) + q * (m : ℤ)) hmZ
                have := Int.emod_nonneg ((j.1 : ℤ) + q * (m : ℤ)) hmZ.ne'; omega⟩ : Fin m) = j := by
              ext; simp [hmod]
            rw [hdiv, hfin, hperm_j]
          rw [hKq] at hpK
          exact Set.mem_iUnion.mpr ⟨q, hpK⟩
        exact hmem_pre
      rw [hΓ_exp t ht] at hmemU
      exact Set.disjoint_left.mp hγ_disj hmemU ⟨t, ht, rfl⟩
    have hG_disj0 : Disjoint (K (j.1 : ℤ)) G := by
      have h0 := hG_disj_K 0
      simp only [zero_mul, add_zero] at h0
      exact h0.symm
    have hG_disj1 : Disjoint G (K ((j.1 : ℤ) + (m : ℤ))) := by simpa using hG_disj_K 1
    have hyMin_G_lo : yMin (K (j.1 : ℤ)) < yMin G := by
      have hge : yMin (K (j.1 : ℤ)) ≤ yMin G := by
        rw [hG_eq, yMin_shiftY hG₀_comp hG₀_L]
        have h1 := Int.floor_le ((yMin G₀ - yMin (K (j.1 : ℤ))) / (2 * Real.pi))
        have h2 := (le_div_iff₀ (by positivity : 0 < 2 * Real.pi)).mp h1
        have hqeq : (q₀ : ℝ) = -(⌊(yMin G₀ - yMin (K (j.1 : ℤ))) / (2 * Real.pi)⌋ : ℝ) := by simp [q₀]
        rw [hqeq, mul_neg, mul_comm (2 * Real.pi)]
        linarith
      refine lt_of_le_of_ne hge fun heq => ?_
      have h1 := yMin_mem (hK_props (j.1 : ℤ)).1 (hK_props (j.1 : ℤ)).2.2.2.1
      have h2 := heq ▸ yMin_mem hG_comp hG_L
      exact Set.disjoint_left.mp hG_disj0 h1 h2
    have hyMin_G_hi : yMin G < yMin (K ((j.1 : ℤ) + (m : ℤ))) := by
      rw [hK_shift (j.1 : ℤ), yMin_shiftY (hK_props (j.1 : ℤ)).1 (hK_props (j.1 : ℤ)).2.2.2.1,
        hG_eq, yMin_shiftY hG₀_comp hG₀_L]
      have h1 := Int.lt_floor_add_one ((yMin G₀ - yMin (K (j.1 : ℤ))) / (2 * Real.pi))
      have h2 := (div_lt_iff₀ (by positivity : 0 < 2 * Real.pi)).mp h1
      have hqeq : (q₀ : ℝ) = -(⌊(yMin G₀ - yMin (K (j.1 : ℤ))) / (2 * Real.pi)⌋ : ℝ) := by simp [q₀]
      rw [hqeq, mul_neg, mul_comm (2 * Real.pi)]
      linarith
    have hKj := hK_props (j.1 : ℤ)
    have hKjm := hK_props ((j.1 : ℤ) + (m : ℤ))
    have hG_in_Aj : G ∩ StripOpen l ⊆ A (j.1 : ℤ) :=
      crossing_interior_mem_aboveStrip hl_pos hKj.1 hKj.2.1 hKj.2.2.1 hKj.2.2.2.1
        hG_comp hG_conn hG_x hG_L hG_R hG_disj0 hyMin_G_lo
    have hG_in_Bjm : G ∩ StripOpen l ⊆ B ((j.1 : ℤ) + (m : ℤ)) :=
      crossing_interior_mem_belowStrip hl_pos hG_comp hG_conn hG_x hG_L
        hKjm.1 hKjm.2.1 hG_disj1 hyMin_G_hi
    refine ⟨Γ, hsh_cont.comp_continuousOn hΓ₀_cont, hΓ_exp, fun t ht => ?_⟩
    have ht_cc : t ∈ Set.Icc t₁ t₂ := ⟨ht.1.le, ht.2.le⟩
    have hpG : Γ t ∈ G := ⟨t, ht_cc, rfl⟩
    have hpS : Γ t ∈ StripOpen l := by
      have hnorm : Real.exp (Γ t).1 = ‖γ t‖ := by rw [← norm_expMap, hΓ_exp t ht_cc]
      have hi := hγ_int t ht
      refine ⟨⟨?_, ?_⟩, trivial⟩
      · rw [← Real.exp_lt_exp, Real.exp_zero, hnorm]; exact hi.1
      · rw [← Real.exp_lt_exp, hnorm]; exact hi.2
    have hA_mem : Γ t ∈ A (a (block i) : ℤ) :=
      hA_anti _ _ (by exact_mod_cast hblockJ_lo j) (hG_in_Aj ⟨hpG, hpS⟩)
    have hB_mem : Γ t ∈ B ((b (block i) : ℤ) + (m : ℤ)) :=
      hB_mono _ _ (by have hhi : j.1 ≤ b (block i) := hblockJ_hi j; omega) (hG_in_Bjm ⟨hpG, hpS⟩)
    exact ⟨hA_mem, hB_mem⟩
  exact ⟨N, W, M, block, hN1, hNle, hM1, fun s => (hA_open _).inter (hB_open _),
    hW_sub, hW_slice, hW_int, hW_two, hcapture⟩

end

end Conjectures.BrownianBuriedPoints.AvoidanceStrip
