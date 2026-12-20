import Conjectures.BrownianBuriedPoints.FrozenTargets.GridFrontier

namespace Conjectures.BrownianBuriedPoints.FrozenTargets

open Set Topology
open Conjectures.BrownianBuriedPoints.ExcursionsBrownianBase
open Conjectures.BrownianBuriedPoints.GridAccess
open Conjectures.BrownianBuriedPoints.LocalAccess

noncomputable section

/-! ### Part 3: `PropertyS` for curves and all-component crossing finiteness -/

private lemma propertyS_of_Icc {X_c : ℝ → ℂ} (hX : Continuous X_c) {a b : ℝ} (hab : a ≤ b) :
    Conjectures.BrownianBuriedPoints.LocalAccessMain.PropertyS (X_c '' Set.Icc a b) := by
  intro ε hε
  have hunif : UniformContinuousOn X_c (Set.Icc a b) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hX.continuousOn
  rw [Metric.uniformContinuousOn_iff] at hunif
  obtain ⟨δ, hδ_pos, hδ⟩ := hunif ε hε
  obtain ⟨n, hn⟩ := exists_nat_gt ((b - a + 1) / δ)
  have hn1 : 1 ≤ n := by
    by_contra h0
    have hn0 : n = 0 := by omega
    rw [hn0] at hn; simp at hn
    have : (0 : ℝ) < (b - a + 1) / δ := div_pos (by linarith) hδ_pos
    linarith
  let seg (k : Fin n) : Set ℝ :=
    Set.Icc (a + (k.1 : ℝ) * (b - a) / (n : ℝ)) (a + ((k.1 + 1 : ℕ) : ℝ) * (b - a) / (n : ℝ))
  let K : Fin n → Set ℂ := fun k => X_c '' seg k
  have hlen : (b - a) / (n : ℝ) < δ := by
    rw [div_lt_iff₀ (by positivity)]
    have h2 : b - a + 1 < (n : ℝ) * δ := (div_lt_iff₀ hδ_pos).mp hn
    linarith
  have hseg_sub : ∀ k : Fin n, seg k ⊆ Set.Icc a b := by
    intro k t ⟨h1, h2⟩
    have hba : 0 ≤ b - a := by linarith
    have hk_le : ((k.1 + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show k.1 + 1 ≤ n by omega)
    have hpos : 0 ≤ (k.1 : ℝ) * (b - a) / (n : ℝ) := by positivity
    have htop : ((k.1 + 1 : ℕ) : ℝ) * (b - a) / (n : ℝ) ≤ b - a := by
      rw [div_le_iff₀ (by positivity)]; nlinarith
    exact ⟨by linarith, by linarith⟩
  refine ⟨n, K, fun k => Set.image_mono (hseg_sub k), ?_, ?_, ?_⟩
  · intro k
    refine (isConnected_Icc ?_).image X_c hX.continuousOn
    have hba : 0 ≤ b - a := by linarith
    have hk : (k.1 : ℝ) ≤ ((k.1 + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ k.1
    have hle : (k.1 : ℝ) * (b - a) / (n : ℝ) ≤ ((k.1 + 1 : ℕ) : ℝ) * (b - a) / (n : ℝ) :=
      div_le_div_of_nonneg_right (by nlinarith) (by positivity)
    linarith
  · rintro k z1 ⟨t1, ht1, rfl⟩ z2 ⟨t2, ht2, rfl⟩
    refine hδ t1 (hseg_sub k ht1) t2 (hseg_sub k ht2) ?_
    rw [Real.dist_eq, abs_lt]
    have hdiff : (a + ((k.1 + 1 : ℕ) : ℝ) * (b - a) / (n : ℝ)) -
        (a + (k.1 : ℝ) * (b - a) / (n : ℝ)) = (b - a) / (n : ℝ) := by push_cast; ring
    exact ⟨by linarith [ht1.1, ht1.2, ht2.1, ht2.2], by linarith [ht1.1, ht1.2, ht2.1, ht2.2]⟩
  · rintro _ ⟨t, ⟨hta, htb⟩, rfl⟩
    simp only [Set.mem_iUnion]
    by_cases hab0 : a = b
    · have ht : t = a := by linarith
      subst ht; subst hab0
      exact ⟨⟨0, by omega⟩, t, by simp [seg], rfl⟩
    · have hba_pos : 0 < b - a := by linarith [lt_of_le_of_ne hab hab0]
      let k : ℕ := min (n - 1) ⌊(n : ℝ) * (t - a) / (b - a)⌋₊
      have hk_lt : k < n := by omega
      refine ⟨⟨k, hk_lt⟩, t, ⟨?_, ?_⟩, rfl⟩
      · dsimp only [seg]
        have hk_le : (k : ℝ) ≤ (n : ℝ) * (t - a) / (b - a) :=
          (by exact_mod_cast min_le_right (n - 1) _ :
            (k : ℝ) ≤ (⌊(n : ℝ) * (t - a) / (b - a)⌋₊ : ℝ)).trans
            (Nat.floor_le (by positivity))
        have h1 := (le_div_iff₀ hba_pos).mp hk_le
        have h2 : (k : ℝ) * (b - a) / (n : ℝ) ≤ t - a := by
          rw [div_le_iff₀ (by positivity)]; linarith
        linarith
      · dsimp only [seg]
        by_cases hmin : ⌊(n : ℝ) * (t - a) / (b - a)⌋₊ < n - 1
        · have hk_eq : k = ⌊(n : ℝ) * (t - a) / (b - a)⌋₊ := Nat.min_eq_right (by omega)
          rw [hk_eq]
          have hlt : (n : ℝ) * (t - a) / (b - a) <
              ((⌊(n : ℝ) * (t - a) / (b - a)⌋₊ + 1 : ℕ) : ℝ) := by
            simpa [Nat.cast_add, Nat.cast_one] using
              Nat.lt_floor_add_one ((n : ℝ) * (t - a) / (b - a))
          have h1 := (div_lt_iff₀ hba_pos).mp hlt
          have h2 : t - a ≤ ((⌊(n : ℝ) * (t - a) / (b - a)⌋₊ + 1 : ℕ) : ℝ) * (b - a) / (n : ℝ) := by
            rw [le_div_iff₀ (by positivity)]; linarith
          linarith
        · have hk_eq : k = n - 1 := Nat.min_eq_left (by omega)
          have hk1 : ((k + 1 : ℕ) : ℝ) = (n : ℝ) := by exact_mod_cast (by omega : k + 1 = n)
          rw [hk1, mul_div_cancel_left₀ _ (by positivity)]
          linarith

private lemma propertyS_union {S₁ S₂ : Set ℂ}
    (h1 : Conjectures.BrownianBuriedPoints.LocalAccessMain.PropertyS S₁)
    (h2 : Conjectures.BrownianBuriedPoints.LocalAccessMain.PropertyS S₂) :
    Conjectures.BrownianBuriedPoints.LocalAccessMain.PropertyS (S₁ ∪ S₂) := by
  intro ε hε
  obtain ⟨M1, K1, hs1, hc1, hd1, hv1⟩ := h1 ε hε
  obtain ⟨M2, K2, hs2, hc2, hd2, hv2⟩ := h2 ε hε
  let K : Fin (M1 + M2) → Set ℂ := fun j =>
    if hj : j.1 < M1 then K1 ⟨j.1, hj⟩ else K2 ⟨j.1 - M1, by omega⟩
  refine ⟨M1 + M2, K, ?_, ?_, ?_, ?_⟩
  · intro j; dsimp only [K]; split_ifs with hj
    · exact (hs1 _).trans Set.subset_union_left
    · exact (hs2 _).trans Set.subset_union_right
  · intro j; dsimp only [K]; split_ifs with hj
    · exact hc1 _
    · exact hc2 _
  · intro j z1 hz1 z2 hz2; dsimp only [K] at hz1 hz2; split_ifs at hz1 hz2 with hj
    · exact hd1 _ z1 hz1 z2 hz2
    · exact hd2 _ z1 hz1 z2 hz2
  · intro z hz
    simp only [Set.mem_iUnion]
    rcases hz with hz1 | hz2
    · obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (hv1 hz1)
      refine ⟨⟨j.1, by omega⟩, ?_⟩
      dsimp only [K]; rw [dite_eq_left j.2]; exact hj
    · obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (hv2 hz2)
      refine ⟨⟨M1 + j.1, by omega⟩, ?_⟩
      dsimp only [K]; rw [dite_eq_right (by omega : ¬ M1 + j.1 < M1)]
      have hsub : M1 + j.1 - M1 = j.1 := by omega
      simpa [hsub] using hj

private lemma propertyS_biUnion_finset {ι : Type*} [DecidableEq ι] (J : Finset ι)
    (F_s : ι → Set ℂ)
    (hF : ∀ i ∈ J, Conjectures.BrownianBuriedPoints.LocalAccessMain.PropertyS (F_s i)) :
    Conjectures.BrownianBuriedPoints.LocalAccessMain.PropertyS (⋃ i ∈ J, F_s i) := by
  induction J using Finset.induction_on with
  | empty =>
    intro ε _
    refine ⟨0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, ?_⟩
    simp
  | @insert a s ha ih =>
    have heq : (⋃ i ∈ insert a s, F_s i) = F_s a ∪ ⋃ i ∈ s, F_s i := by
      ext z; simp
    rw [heq]
    exact propertyS_union (hF a (Finset.mem_insert_self a s))
      (ih (fun i hi => hF i (Finset.mem_insert_of_mem hi)))

/-- Only finitely many complementary components of a planar curve `X_c '' [0, u]` can meet
    `ball x (r / 16)` while failing to stay inside `ball x r`. -/
lemma finite_all_crossing_components
    {X_c : ℝ → ℂ} (hX : Continuous X_c) {u : ℝ} (hu : 0 ≤ u) (x : ℂ) {r : ℝ} (hr : 0 < r) :
    ({G : Set ℂ | ∃ z ∈ (X_c '' Set.Icc (0 : ℝ) u)ᶜ ∩ Metric.ball x (r / 16),
      ¬ connectedComponentIn (X_c '' Set.Icc (0 : ℝ) u)ᶜ z ⊆ Metric.ball x r ∧
      G = connectedComponentIn (X_c '' Set.Icc (0 : ℝ) u)ᶜ z}).Finite := by
  classical
  set S : Set ℂ := X_c '' Set.Icc (0 : ℝ) u
  have hunif : UniformContinuousOn X_c (Set.Icc (0 : ℝ) u) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hX.continuousOn
  rw [Metric.uniformContinuousOn_iff] at hunif
  obtain ⟨δ, hδ_pos, hδ⟩ := hunif (r / 64) (by linarith)
  obtain ⟨n, hn⟩ := exists_nat_gt ((u + 1) / δ)
  have hn1 : 1 ≤ n := by
    by_contra h0
    have hn0 : n = 0 := by omega
    rw [hn0] at hn; simp at hn
    have : (0 : ℝ) < (u + 1) / δ := div_pos (by linarith) hδ_pos
    linarith
  let seg (k : Fin n) : Set ℝ :=
    Set.Icc ((k.1 : ℝ) * u / (n : ℝ)) (((k.1 + 1 : ℕ) : ℝ) * u / (n : ℝ))
  let piece (k : Fin n) : Set ℂ := X_c '' seg k
  have hseg_le : ∀ k : Fin n, (k.1 : ℝ) * u / (n : ℝ) ≤ ((k.1 + 1 : ℕ) : ℝ) * u / (n : ℝ) := by
    intro k
    have hk : (k.1 : ℝ) ≤ ((k.1 + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ k.1
    exact div_le_div_of_nonneg_right (by nlinarith) (by positivity)
  have hseg_sub : ∀ k : Fin n, seg k ⊆ Set.Icc (0 : ℝ) u := by
    intro k t ⟨h1, h2⟩
    have hk_le : ((k.1 + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show k.1 + 1 ≤ n by omega)
    have hpos : 0 ≤ (k.1 : ℝ) * u / (n : ℝ) := by positivity
    have htop : ((k.1 + 1 : ℕ) : ℝ) * u / (n : ℝ) ≤ u := by
      rw [div_le_iff₀ (by positivity)]; nlinarith
    exact ⟨by linarith, by linarith⟩
  have hpiece_diam : ∀ k : Fin n, ∀ z1 ∈ piece k, ∀ z2 ∈ piece k, dist z1 z2 < r / 64 := by
    rintro k z1 ⟨t1, ht1, rfl⟩ z2 ⟨t2, ht2, rfl⟩
    refine hδ t1 (hseg_sub k ht1) t2 (hseg_sub k ht2) ?_
    rw [Real.dist_eq, abs_lt]
    have hlen : u / (n : ℝ) < δ := by
      rw [div_lt_iff₀ (by positivity)]
      have h2 : u + 1 < (n : ℝ) * δ := (div_lt_iff₀ hδ_pos).mp hn
      linarith
    have hdiff : ((k.1 + 1 : ℕ) : ℝ) * u / (n : ℝ) - (k.1 : ℝ) * u / (n : ℝ) = u / (n : ℝ) := by
      push_cast; ring
    exact ⟨by linarith [ht1.1, ht1.2, ht2.1, ht2.2], by linarith [ht1.1, ht1.2, ht2.1, ht2.2]⟩
  have hS_cov : S ⊆ ⋃ k : Fin n, piece k := by
    rintro _ ⟨t, ⟨ht0, htu⟩, rfl⟩
    simp only [Set.mem_iUnion]
    by_cases hu0 : u = 0
    · have ht : t = 0 := by linarith
      subst ht; subst hu0
      exact ⟨⟨0, by omega⟩, 0, by simp [seg], rfl⟩
    · have hu_pos : 0 < u := lt_of_le_of_ne hu (Ne.symm hu0)
      let k : ℕ := min (n - 1) ⌊(n : ℝ) * t / u⌋₊
      have hk_lt : k < n := by omega
      refine ⟨⟨k, hk_lt⟩, t, ⟨?_, ?_⟩, rfl⟩
      · dsimp only [seg]
        have hk_le : (k : ℝ) ≤ (n : ℝ) * t / u :=
          (by exact_mod_cast min_le_right (n - 1) _ :
            (k : ℝ) ≤ (⌊(n : ℝ) * t / u⌋₊ : ℝ)).trans (Nat.floor_le (by positivity))
        have h1 := (le_div_iff₀ hu_pos).mp hk_le
        rw [div_le_iff₀ (by positivity)]; linarith
      · dsimp only [seg]
        by_cases hmin : ⌊(n : ℝ) * t / u⌋₊ < n - 1
        · have hk_eq : k = ⌊(n : ℝ) * t / u⌋₊ := Nat.min_eq_right (by omega)
          rw [hk_eq]
          have hlt : (n : ℝ) * t / u < ((⌊(n : ℝ) * t / u⌋₊ + 1 : ℕ) : ℝ) := by
            simpa [Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one ((n : ℝ) * t / u)
          have h1 := (div_lt_iff₀ hu_pos).mp hlt
          rw [le_div_iff₀ (by positivity)]; linarith
        · have hk_eq : k = n - 1 := Nat.min_eq_left (by omega)
          have hk1 : ((k + 1 : ℕ) : ℝ) = (n : ℝ) := by exact_mod_cast (by omega : k + 1 = n)
          rw [hk1, mul_div_cancel_left₀ _ (by positivity)]
          exact htu
  -- Truncate to pieces meeting ball x (7 * r / 8)
  set J : Finset (Fin n) := Finset.univ.filter (fun k => (piece k ∩ Metric.ball x (7 * r / 8)).Nonempty)
  set S_sub : Set ℂ := ⋃ k ∈ J, piece k
  have hS_sub_closed : IsClosed S_sub :=
    (Finset.finite_toSet J).isClosed_biUnion fun k _ => (isCompact_Icc.image hX).isClosed
  have hS_sub_PS : Conjectures.BrownianBuriedPoints.LocalAccessMain.PropertyS S_sub :=
    propertyS_biUnion_finset J piece fun k _ => propertyS_of_Icc hX (hseg_le k)
  have hS_sub_sub_S : S_sub ⊆ S := by
    intro z hz
    simp only [S_sub, Set.mem_iUnion] at hz
    rcases hz with ⟨k, _, hzk⟩
    exact Set.image_mono (hseg_sub k) hzk
  have hS_inter_sub : S ∩ Metric.ball x (7 * r / 8) ⊆ S_sub := by
    intro z ⟨hzS, hzb⟩
    obtain ⟨k, hzk⟩ := Set.mem_iUnion.mp (hS_cov hzS)
    exact Set.mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_univ k, z, hzk, hzb⟩) hzk
  have hS_sub_ball : S_sub ⊆ Metric.ball x (57 * r / 64) := by
    intro z hz
    simp only [S_sub, Set.mem_iUnion] at hz
    rcases hz with ⟨k, hkJ, hzk⟩
    obtain ⟨w, hwk, hwb⟩ := (Finset.mem_filter.mp hkJ).2
    rw [Metric.mem_ball] at hwb ⊢
    have hd := hpiece_diam k z hzk w hwk
    linarith [dist_triangle z w x]
  let y_inf : ℂ := x + (r : ℂ)
  have hy_inf_dist : dist y_inf x = r := by
    simp [y_inf, dist_eq_norm, abs_of_pos hr]
  have hext_sub : {w : ℂ | 57 * r / 64 < dist w x} ⊆ S_subᶜ := by
    intro w hw hwS
    have hb : dist w x < 57 * r / 64 := hS_sub_ball hwS
    linarith [show 57 * r / 64 < dist w x from hw]
  have hy_inf_ext : y_inf ∈ {w : ℂ | 57 * r / 64 < dist w x} := by
    change 57 * r / 64 < dist y_inf x; rw [hy_inf_dist]; linarith
  have hy_inf_not : y_inf ∉ S_sub := hext_sub hy_inf_ext
  set G_inf : Set ℂ := connectedComponentIn S_subᶜ y_inf
  have hext_in_Ginf : {w : ℂ | 57 * r / 64 < dist w x} ⊆ G_inf :=
    (isConnected_compl_closedBall x (by positivity)).isPreconnected.subset_connectedComponentIn
      hy_inf_ext hext_sub
  have hGinf_not : ¬ G_inf ⊆ Metric.ball x (7 * r / 8) := by
    intro hsub
    have hyb : dist y_inf x < 7 * r / 8 := hsub (mem_connectedComponentIn hy_inf_not)
    rw [hy_inf_dist] at hyb; linarith
  set ℱ_sub : Set (Set ℂ) :=
    {V : Set ℂ | ∃ z ∈ G_inf ∩ Metric.ball x ((7 * r / 8) / 8),
      V = connectedComponentIn (G_inf ∩ Metric.ball x (7 * r / 8)) z}
  have hℱ_fin : ℱ_sub.Finite :=
    Conjectures.BrownianBuriedPoints.LocalAccessMain.finite_crossing_components
      hS_sub_closed hS_sub_PS (by linarith) hGinf_not
  -- Map each global crossing component G to a nonempty subset V ∈ ℱ_sub
  set 𝒢 : Set (Set ℂ) :=
    {G : Set ℂ | ∃ z ∈ Sᶜ ∩ Metric.ball x (r / 16),
      ¬ connectedComponentIn Sᶜ z ⊆ Metric.ball x r ∧ G = connectedComponentIn Sᶜ z}
  have hpick : ∀ G ∈ 𝒢, ∃ V ∈ ℱ_sub, V.Nonempty ∧ V ⊆ G := by
    rintro G ⟨z, ⟨hzSc, hzb⟩, hGnot, rfl⟩
    obtain ⟨w, hwG, hwnotb⟩ := Set.not_subset.mp hGnot
    have hw_dist : r ≤ dist w x := by rw [Metric.mem_ball] at hwnotb; linarith
    have hw_Ginf : w ∈ G_inf := hext_in_Ginf (by change 57 * r / 64 < dist w x; linarith)
    have hG_conn : IsConnected (connectedComponentIn Sᶜ z) :=
      isConnected_connectedComponentIn_iff.mpr hzSc
    have hG_sub_Ginf : connectedComponentIn Sᶜ z ⊆ G_inf := by
      dsimp only [G_inf] at hw_Ginf ⊢
      rw [connectedComponentIn_eq hw_Ginf]
      exact hG_conn.isPreconnected.subset_connectedComponentIn hwG
        ((connectedComponentIn_subset Sᶜ z).trans (Set.compl_subset_compl.mpr hS_sub_sub_S))
    have hz_Ginf : z ∈ G_inf := hG_sub_Ginf (mem_connectedComponentIn hzSc)
    have hz_small : z ∈ Metric.ball x ((7 * r / 8) / 8) :=
      Metric.ball_subset_ball (by linarith) hzb
    set V := connectedComponentIn (G_inf ∩ Metric.ball x (7 * r / 8)) z
    refine ⟨V, ⟨z, ⟨hz_Ginf, hz_small⟩, rfl⟩,
      ⟨z, mem_connectedComponentIn ⟨hz_Ginf, Metric.ball_subset_ball (by linarith) hzb⟩⟩, ?_⟩
    have hV_conn : IsConnected V :=
      isConnected_connectedComponentIn_iff.mpr ⟨hz_Ginf, Metric.ball_subset_ball (by linarith) hzb⟩
    have hV_sub_Sc : V ⊆ Sᶜ := by
      intro q hq hqS
      have hq' := connectedComponentIn_subset _ _ hq
      have hqSsub : q ∈ S_sub := hS_inter_sub ⟨hqS, hq'.2⟩
      exact connectedComponentIn_subset S_subᶜ y_inf hq'.1 hqSsub
    exact hV_conn.isPreconnected.subset_connectedComponentIn
      (mem_connectedComponentIn ⟨hz_Ginf, Metric.ball_subset_ball (by linarith) hzb⟩) hV_sub_Sc
  -- Embed 𝒢 into ℱ_sub injectively (distinct G ∈ 𝒢 are pairwise disjoint!)
  choose fV hfV_mem hfV_ne hfV_sub using fun (G : 𝒢) => hpick G.1 G.2
  have hfV_inj : Function.Injective fV := by
    intro G1 G2 heq
    obtain ⟨q, hq⟩ := hfV_ne G1
    have hq1 : q ∈ G1.1 := hfV_sub G1 hq
    have hq2 : q ∈ G2.1 := hfV_sub G2 (heq ▸ hq)
    rcases G1.2 with ⟨z1, _, _, hG1⟩
    rcases G2.2 with ⟨z2, _, _, hG2⟩
    apply Subtype.ext
    rw [hG1] at hq1 ⊢
    rw [hG2] at hq2 ⊢
    exact (connectedComponentIn_eq hq1).trans (connectedComponentIn_eq hq2).symm
  have hsub_fin : Finite 𝒢 := @Finite.of_injective _ _ hℱ_fin.to_subtype
    (fun G : 𝒢 => (⟨fV G, hfV_mem G⟩ : ℱ_sub))
    (fun G1 G2 h => hfV_inj (congrArg Subtype.val h))
  exact Set.toFinite 𝒢

/-! ### Part 4: Buried points cannot be essential points of a finite separator -/

private lemma not_mem_closure_both_of_mem_KSet
    {X_c : ℝ → ℂ} (hX : Continuous X_c) {u : ℝ} (hu : 0 ≤ u)
    {F_sep : Finset ℂ} {U V : Set ℂ} (hU : IsOpen U) (hV : IsOpen V) (hUV : Disjoint U V)
    (hcov : (X_c '' Set.Icc (0 : ℝ) u) \ (F_sep : Set ℂ) ⊆ U ∪ V)
    {z : ℂ} (hzK : z ∈ KSet (X_c '' Set.Icc (0 : ℝ) u)) :
    ¬ (z ∈ closure ((X_c '' Set.Icc (0 : ℝ) u) ∩ U) ∧
       z ∈ closure ((X_c '' Set.Icc (0 : ℝ) u) ∩ V)) := by
  classical
  rintro ⟨hz_clU, hz_clV⟩
  set S : Set ℂ := X_c '' Set.Icc (0 : ℝ) u
  have hS_comp : IsCompact S := isCompact_Icc.image hX
  have hS_closed : IsClosed S := hS_comp.isClosed
  have hS_conn : IsConnected S := (isConnected_Icc hu).image X_c hX.continuousOn
  have hzS : z ∈ S := hzK.1
  have hz_notU : z ∉ U := by
    intro hzU
    obtain ⟨w, hwU, _, hwV⟩ := mem_closure_iff.mp hz_clV U hU hzU
    exact Set.disjoint_left.mp hUV hwU hwV
  have hz_notV : z ∉ V := by
    intro hzV
    obtain ⟨w, hwV, _, hwU⟩ := mem_closure_iff.mp hz_clU V hV hzV
    exact Set.disjoint_left.mp hUV hwU hwV
  -- Choose ε > 0 so closedBall z ε is disjoint from F_sep.erase z
  have hF_closed : IsClosed ((F_sep.erase z : Finset ℂ) : Set ℂ) :=
    (Finset.finite_toSet _).isClosed
  have hz_not_Fer : z ∉ ((F_sep.erase z : Finset ℂ) : Set ℂ) := by simp
  obtain ⟨ε0, hε0, hball_ε0⟩ := Metric.isOpen_iff.mp hF_closed.isOpen_compl z hz_not_Fer
  set ε : ℝ := ε0 / 2
  have hε : 0 < ε := half_pos hε0
  have hcb_disj_Fer : ∀ w ∈ Metric.closedBall z ε, w ≠ z → w ∉ (F_sep : Set ℂ) := by
    intro w hw hwne hwF
    have hw_er : w ∈ ((F_sep.erase z : Finset ℂ) : Set ℂ) :=
      Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hwne, Finset.mem_coe.mp hwF⟩)
    exact hball_ε0 (Metric.closedBall_subset_ball (half_lt_self hε0) hw) hw_er
  -- Apply finite_all_crossing_components at (z, ε)
  set 𝒢 : Set (Set ℂ) :=
    {G : Set ℂ | ∃ y ∈ Sᶜ ∩ Metric.ball z (ε / 16),
      ¬ connectedComponentIn Sᶜ y ⊆ Metric.ball z ε ∧ G = connectedComponentIn Sᶜ y}
  have h𝒢_fin : 𝒢.Finite := finite_all_crossing_components hX hu z hε
  have hz_not_clG : ∀ y : ℂ, y ∉ S → z ∉ closure (connectedComponentIn Sᶜ y) := by
    intro y hy hcl
    have hG_open : IsOpen (connectedComponentIn Sᶜ y) :=
      Conjectures.BrownianBuriedPoints.LocalAccessMain.isOpen_connectedComponentIn_complex
        hS_closed.isOpen_compl y
    have hfr : z ∈ frontier (connectedComponentIn Sᶜ y) :=
      ⟨hcl, fun hi => connectedComponentIn_subset Sᶜ y (interior_subset hi) hzS⟩
    exact hzK.2 ⟨y, hy, hfr⟩
  -- For each G ∈ 𝒢, pick ρ_G > 0 with Disjoint (ball z ρ_G) G
  have hsep_G : ∀ G ∈ 𝒢, ∃ ρ > 0, Disjoint (Metric.ball z ρ) G := by
    rintro G ⟨y, ⟨hySc, _⟩, _, rfl⟩
    obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.mp isClosed_closure.isOpen_compl z (hz_not_clG y hySc)
    exact ⟨ρ, hρ, Set.disjoint_left.mpr fun w hwb hwG => hball hwb (subset_closure hwG)⟩
  choose ρG hρG_pos hρG_disj using hsep_G
  -- Uniform radius r1 > 0 avoiding all G ∈ 𝒢
  let radG (G : Set ℂ) : ℝ := if hG : G ∈ 𝒢 then ρG G hG else ε / 16
  obtain ⟨r1, hr1_pos, hr1_le, hr1_disj⟩ :
      ∃ r1 > 0, r1 ≤ ε / 16 ∧ ∀ G ∈ 𝒢, Disjoint (Metric.ball z r1) G := by
    by_cases hGe : h𝒢_fin.toFinset.Nonempty
    · obtain ⟨G0, hG0m, hG0min⟩ := h𝒢_fin.toFinset.exists_min_image radG hGe
      have hG0 : G0 ∈ 𝒢 := h𝒢_fin.mem_toFinset.mp hG0m
      have hrad0_pos : 0 < radG G0 := by dsimp only [radG]; rw [dite_eq_left hG0]; exact hρG_pos G0 hG0
      refine ⟨min (ε / 16) (radG G0), lt_min (by linarith) hrad0_pos, min_le_left _ _, fun G hG => ?_⟩
      have hle : min (ε / 16) (radG G0) ≤ ρG G hG := by
        have h1 : radG G0 ≤ radG G := hG0min G (h𝒢_fin.mem_toFinset.mpr hG)
        dsimp only [radG] at h1; rw [dite_eq_left hG] at h1
        exact (min_le_right _ _).trans h1
      exact (hρG_disj G hG).mono_left (Metric.ball_subset_ball hle)
    · refine ⟨ε / 16, by linarith, le_rfl, fun G hG => ?_⟩
      exact absurd ⟨G, h𝒢_fin.mem_toFinset.mpr hG⟩ hGe
  -- Every component G of Sᶜ meeting ball z r1 satisfies frontier G ⊆ U or frontier G ⊆ V!
  have hcomp_dich : ∀ w ∈ Metric.ball z r1, w ∉ S →
      frontier (connectedComponentIn Sᶜ w) ⊆ U ∨ frontier (connectedComponentIn Sᶜ w) ⊆ V := by
    intro w hwb hwS
    set G := connectedComponentIn Sᶜ w
    have hG_sub_ball : G ⊆ Metric.ball z ε := by
      by_contra hnot
      have hG_mem : G ∈ 𝒢 := ⟨w, ⟨hwS, Metric.ball_subset_ball hr1_le hwb⟩, hnot, rfl⟩
      exact Set.disjoint_left.mp (hr1_disj G hG_mem) hwb (mem_connectedComponentIn hwS)
    have hfr_sub_UV : frontier G ⊆ U ∪ V := by
      intro p hp
      have hpS : p ∈ S := frontier_connectedComponentIn_compl_subset hS_closed w hp
      have hp_cb : p ∈ Metric.closedBall z ε :=
        (closure_mono hG_sub_ball hp.1) |> fun h =>
          (Metric.closure_ball_subset_closedBall : closure (Metric.ball z ε) ⊆ Metric.closedBall z ε) h
      have hp_ne : p ≠ z := fun heq => hzK.2 ⟨w, hwS, heq ▸ hp⟩
      exact hcov ⟨hpS, hcb_disj_Fer p hp_cb hp_ne⟩
    have hfr_conn : IsConnected (frontier G) := isConnected_frontier_component_compl hS_comp hS_conn hwS
    by_cases h1 : (frontier G ∩ U).Nonempty
    · left
      intro p hp
      rcases hfr_sub_UV hp with hpU | hpV
      · exact hpU
      · exfalso
        have hmem := hfr_conn.isPreconnected U V hU hV hfr_sub_UV h1 ⟨p, hp, hpV⟩
        rcases hmem with ⟨q, _, hqU, hqV⟩
        exact Set.disjoint_left.mp hUV hqU hqV
    · right
      intro p hp
      rcases hfr_sub_UV hp with hpU | hpV
      · exact absurd ⟨p, hp, hpU⟩ h1
      · exact hpV
  -- Define open partition Ω_U, Ω_V of punctured ball B* = ball z (r1 / 2) \ {z}
  set Bstar : Set ℂ := Metric.ball z (r1 / 2) \ {z}
  set ΩU : Set ℂ :=
    {w ∈ Bstar | (w ∈ S ∧ w ∈ U) ∨ (w ∉ S ∧ frontier (connectedComponentIn Sᶜ w) ⊆ U)}
  set ΩV : Set ℂ :=
    {w ∈ Bstar | (w ∈ S ∧ w ∈ V) ∨ (w ∉ S ∧ frontier (connectedComponentIn Sᶜ w) ⊆ V)}
  have hBstar_open : IsOpen Bstar := Metric.isOpen_ball.sdiff isClosed_singleton
  -- Helper proving openness for both ΩU and ΩV symmetrically
  have hΩ_open : ∀ (U1 U2 : Set ℂ), IsOpen U1 → Disjoint U1 U2 →
      (∀ w ∈ Metric.ball z r1, w ∉ S →
        frontier (connectedComponentIn Sᶜ w) ⊆ U1 ∨ frontier (connectedComponentIn Sᶜ w) ⊆ U2) →
      IsOpen {w ∈ Bstar | (w ∈ S ∧ w ∈ U1) ∨ (w ∉ S ∧ frontier (connectedComponentIn Sᶜ w) ⊆ U1)} := by
    intro U1 U2 hU1 hU12 hdich
    rw [Metric.isOpen_iff]
    rintro w ⟨hwB, hw_case⟩
    rcases hw_case with ⟨hwS, hwU1⟩ | ⟨hwnS, hwfr1⟩
    · -- Case w ∈ S ∩ U1
      obtain ⟨δ0, hδ0, hball0⟩ := Metric.isOpen_iff.mp (hU1.inter hBstar_open) w ⟨hwU1, hwB⟩
      set δ : ℝ := δ0 / 2
      have hδ : 0 < δ := half_pos hδ0
      have hcb_sub : Metric.closedBall w δ ⊆ U1 ∩ Bstar :=
        (Metric.closedBall_subset_ball (half_lt_self hδ0)).trans hball0
      set 𝒢w : Set (Set ℂ) :=
        {G : Set ℂ | ∃ y ∈ Sᶜ ∩ Metric.ball w (δ / 16),
          ¬ connectedComponentIn Sᶜ y ⊆ Metric.ball w δ ∧ G = connectedComponentIn Sᶜ y}
      have h𝒢w_fin : 𝒢w.Finite := finite_all_crossing_components hX hu w hδ
      set 𝒢w2 : Set (Set ℂ) := {G ∈ 𝒢w | frontier G ⊆ U2}
      have h𝒢w2_fin : 𝒢w2.Finite := h𝒢w_fin.subset fun _ h => h.1
      have hsep_w : ∀ G ∈ 𝒢w2, ∃ ρ > 0, Disjoint (Metric.ball w ρ) G := by
        rintro G ⟨⟨y, ⟨_, _⟩, _, rfl⟩, hfr2⟩
        have hw_not_cl : w ∉ closure (connectedComponentIn Sᶜ y) := by
          intro hcl
          have hfr : w ∈ frontier (connectedComponentIn Sᶜ y) :=
            ⟨hcl, fun hi => connectedComponentIn_subset Sᶜ y (interior_subset hi) hwS⟩
          exact Set.disjoint_left.mp hU12 hwU1 (hfr2 hfr)
        obtain ⟨ρ, hρ, hb⟩ := Metric.isOpen_iff.mp isClosed_closure.isOpen_compl w hw_not_cl
        exact ⟨ρ, hρ, Set.disjoint_left.mpr fun q hqb hqG => hb hqb (subset_closure hqG)⟩
      choose ρw hρw_pos hρw_disj using hsep_w
      let radW (G : Set ℂ) : ℝ := if hG : G ∈ 𝒢w2 then ρw G hG else δ / 16
      obtain ⟨δ', hδ'_pos, hδ'_le, hδ'_disj⟩ :
          ∃ δ' > 0, δ' ≤ δ / 16 ∧ ∀ G ∈ 𝒢w2, Disjoint (Metric.ball w δ') G := by
        by_cases hne : h𝒢w2_fin.toFinset.Nonempty
        · obtain ⟨G0, hG0m, hG0min⟩ := h𝒢w2_fin.toFinset.exists_min_image radW hne
          have hG0 : G0 ∈ 𝒢w2 := h𝒢w2_fin.mem_toFinset.mp hG0m
          have hr0 : 0 < radW G0 := by dsimp only [radW]; rw [dite_eq_left hG0]; exact hρw_pos G0 hG0
          refine ⟨min (δ / 16) (radW G0), lt_min (by linarith) hr0, min_le_left _ _, fun G hG => ?_⟩
          have hle : min (δ / 16) (radW G0) ≤ ρw G hG := by
            have h1 : radW G0 ≤ radW G := hG0min G (h𝒢w2_fin.mem_toFinset.mpr hG)
            dsimp only [radW] at h1; rw [dite_eq_left hG] at h1
            exact (min_le_right _ _).trans h1
          exact (hρw_disj G hG).mono_left (Metric.ball_subset_ball hle)
        · refine ⟨δ / 16, by linarith, le_rfl, fun G hG => ?_⟩
          exact absurd ⟨G, h𝒢w2_fin.mem_toFinset.mpr hG⟩ hne
      refine ⟨δ', hδ'_pos, fun q hqb => ?_⟩
      have hq_cb : q ∈ Metric.closedBall w δ :=
        Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith) hqb)
      have hq_U1B : q ∈ U1 ∩ Bstar := hcb_sub hq_cb
      refine ⟨hq_U1B.2, ?_⟩
      by_cases hqS : q ∈ S
      · exact Or.inl ⟨hqS, hq_U1B.1⟩
      · right
        refine ⟨hqS, ?_⟩
        have hq_r1 : q ∈ Metric.ball z r1 :=
          Metric.ball_subset_ball (by linarith) hq_U1B.2.1
        rcases hdich q hq_r1 hqS with h1 | h2
        · exact h1
        · exfalso
          set G := connectedComponentIn Sᶜ q
          have hG_not_sub : ¬ G ⊆ Metric.ball w δ := by
            intro hsub
            have hfr_ne : (frontier G).Nonempty :=
              frontier_nonempty_of_ne_empty_univ ⟨q, mem_connectedComponentIn hqS⟩
                ⟨z, fun h => connectedComponentIn_subset Sᶜ q h hzS⟩
            rcases hfr_ne with ⟨p, hp⟩
            have hp_cb : p ∈ Metric.closedBall w δ :=
              Metric.closure_ball_subset_closedBall (closure_mono hsub hp.1)
            exact Set.disjoint_left.mp hU12 (hcb_sub hp_cb).1 (h2 hp)
          have hG_mem2 : G ∈ 𝒢w2 :=
            ⟨⟨q, ⟨hqS, Metric.ball_subset_ball hδ'_le hqb⟩, hG_not_sub, rfl⟩, h2⟩
          exact Set.disjoint_left.mp (hδ'_disj G hG_mem2) hqb (mem_connectedComponentIn hqS)
    · -- Case w ∉ S
      set G := connectedComponentIn Sᶜ w
      have hG_open : IsOpen G :=
        Conjectures.BrownianBuriedPoints.LocalAccessMain.isOpen_connectedComponentIn_complex
          hS_closed.isOpen_compl w
      obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.mp (hG_open.inter hBstar_open) w
        ⟨mem_connectedComponentIn hwnS, hwB⟩
      refine ⟨ρ, hρ, fun q hqb => ?_⟩
      have hqG : q ∈ G := (hball hqb).1
      have hqB : q ∈ Bstar := (hball hqb).2
      have hqnS : q ∉ S := connectedComponentIn_subset Sᶜ w hqG
      have hGeq : connectedComponentIn Sᶜ q = G := (connectedComponentIn_eq hqG).symm
      exact ⟨hqB, Or.inr ⟨hqnS, hGeq.symm ▸ hwfr1⟩⟩
  have hΩU_open : IsOpen ΩU := hΩ_open U V hU hUV hcomp_dich
  have hΩV_open : IsOpen ΩV := hΩ_open V U hV hUV.symm
    (fun w hwb hwS => (hcomp_dich w hwb hwS).symm)
  have hBstar_cov : Bstar ⊆ ΩU ∪ ΩV := by
    intro w hwB
    have hw_r1 : w ∈ Metric.ball z r1 := Metric.ball_subset_ball (by linarith) hwB.1
    by_cases hwS : w ∈ S
    · have hw_cb : w ∈ Metric.closedBall z ε :=
        Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith) hw_r1)
      have hw_notF : w ∉ (F_sep : Set ℂ) := hcb_disj_Fer w hw_cb hwB.2
      rcases hcov ⟨hwS, hw_notF⟩ with hwU | hwV
      · exact Or.inl ⟨hwB, Or.inl ⟨hwS, hwU⟩⟩
      · exact Or.inr ⟨hwB, Or.inl ⟨hwS, hwV⟩⟩
    · rcases hcomp_dich w hw_r1 hwS with h1 | h2
      · exact Or.inl ⟨hwB, Or.inr ⟨hwS, h1⟩⟩
      · exact Or.inr ⟨hwB, Or.inr ⟨hwS, h2⟩⟩
  have hΩU_ne : (Bstar ∩ ΩU).Nonempty := by
    obtain ⟨w, hwb, hwS, hwU⟩ := mem_closure_iff.mp hz_clU (Metric.ball z (r1 / 2))
      Metric.isOpen_ball (Metric.mem_ball_self (by linarith))
    have hwne : w ≠ z := fun heq => hz_notU (heq ▸ hwU)
    exact ⟨w, ⟨hwb, hwne⟩, ⟨hwb, hwne⟩, Or.inl ⟨hwS, hwU⟩⟩
  have hΩV_ne : (Bstar ∩ ΩV).Nonempty := by
    obtain ⟨w, hwb, hwS, hwV⟩ := mem_closure_iff.mp hz_clV (Metric.ball z (r1 / 2))
      Metric.isOpen_ball (Metric.mem_ball_self (by linarith))
    have hwne : w ≠ z := fun heq => hz_notV (heq ▸ hwV)
    exact ⟨w, ⟨hwb, hwne⟩, ⟨hwb, hwne⟩, Or.inl ⟨hwS, hwV⟩⟩
  have hmem := (isConnected_punctured_ball z (half_pos hr1_pos)).isPreconnected
    ΩU ΩV hΩU_open hΩV_open hBstar_cov hΩU_ne hΩV_ne
  rcases hmem with ⟨w, _, ⟨_, hw1⟩, ⟨_, hw2⟩⟩
  rcases hw1 with ⟨hwS, hwU⟩ | ⟨hwnS, hfrU⟩
  · rcases hw2 with ⟨_, hwV⟩ | ⟨hwnS, _⟩
    · exact Set.disjoint_left.mp hUV hwU hwV
    · exact hwnS hwS
  · rcases hw2 with ⟨hwS, _⟩ | ⟨_, hfrV⟩
    · exact hwnS hwS
    · have hfr_ne : (frontier (connectedComponentIn Sᶜ w)).Nonempty :=
        frontier_nonempty_of_ne_empty_univ ⟨w, mem_connectedComponentIn hwnS⟩
          ⟨z, fun h => connectedComponentIn_subset Sᶜ w h hzS⟩
      rcases hfr_ne with ⟨p, hp⟩
      exact Set.disjoint_left.mp hUV (hfrU hp) (hfrV hp)

/-- No buried point `z ∈ KSet S` can be an essential point of a finite separator of `A, B`
    in a planar Peano continuum `S = X_c '' [0, u]`. -/
theorem finSepSet_erase_of_mem_KSet
    {X_c : ℝ → ℂ} (hX : Continuous X_c) {u : ℝ} (hu : 0 ≤ u)
    {A B : Set ℂ} {F_sep : Finset ℂ} {z : ℂ}
    (hzK : z ∈ KSet (X_c '' Set.Icc (0 : ℝ) u)) (hzA : z ∉ A) (hzB : z ∉ B)
    (hsep : FinSepSet (X_c '' Set.Icc (0 : ℝ) u) A B F_sep) :
    FinSepSet (X_c '' Set.Icc (0 : ℝ) u) A B (F_sep.erase z) := by
  set S : Set ℂ := X_c '' Set.Icc (0 : ℝ) u
  rcases hsep with ⟨U, V, hU, hV, hUV, hcov, hA, hB⟩
  have hnot_both := not_mem_closure_both_of_mem_KSet hX hu hU hV hUV hcov hzK
  by_cases hVcl : z ∈ closure (S ∩ V)
  · have hUcl : z ∉ closure (S ∩ U) := fun h => hnot_both ⟨h, hVcl⟩
    obtain ⟨δ0, hδ0, hball⟩ := Metric.isOpen_iff.mp isClosed_closure.isOpen_compl z hUcl
    set δ : ℝ := δ0 / 2
    have hδ : 0 < δ := half_pos hδ0
    have hcb_disj : Disjoint (Metric.closedBall z δ) (S ∩ U) :=
      Set.disjoint_left.mpr fun w hwb hwSU =>
        hball (Metric.closedBall_subset_ball (half_lt_self hδ0) hwb) (subset_closure hwSU)
    refine ⟨U \ Metric.closedBall z δ, V ∪ Metric.ball z δ,
      hU.sdiff Metric.isClosed_closedBall, hV.union Metric.isOpen_ball, ?_, ?_, ?_, ?_⟩
    · rw [Set.disjoint_left]
      rintro w ⟨hwU, hwnc⟩ (hwV | hwb)
      · exact Set.disjoint_left.mp hUV hwU hwV
      · exact hwnc (Metric.ball_subset_closedBall hwb)
    · intro w ⟨hwS, hwne⟩
      by_cases hwz : w = z
      · subst hwz; exact Or.inr (Or.inr (Metric.mem_ball_self hδ))
      · have hwF : w ∉ (F_sep : Set ℂ) := fun h =>
          hwne (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hwz, Finset.mem_coe.mp h⟩))
        rcases hcov ⟨hwS, hwF⟩ with hwU | hwV
        · exact Or.inl ⟨hwU, Set.disjoint_right.mp hcb_disj ⟨hwS, hwU⟩⟩
        · exact Or.inr (Or.inl hwV)
    · intro w ⟨hwA, hwS, hwne⟩
      have hwz : w ≠ z := fun heq => hzA (heq ▸ hwA)
      have hwF : w ∉ (F_sep : Set ℂ) := fun h =>
        hwne (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hwz, Finset.mem_coe.mp h⟩))
      have hwU : w ∈ U := hA ⟨hwA, hwS, hwF⟩
      exact ⟨hwU, Set.disjoint_right.mp hcb_disj ⟨hwS, hwU⟩⟩
    · intro w ⟨hwB, hwS, hwne⟩
      have hwz : w ≠ z := fun heq => hzB (heq ▸ hwB)
      have hwF : w ∉ (F_sep : Set ℂ) := fun h =>
        hwne (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hwz, Finset.mem_coe.mp h⟩))
      exact Or.inl (hB ⟨hwB, hwS, hwF⟩)
  · obtain ⟨δ0, hδ0, hball⟩ := Metric.isOpen_iff.mp isClosed_closure.isOpen_compl z hVcl
    set δ : ℝ := δ0 / 2
    have hδ : 0 < δ := half_pos hδ0
    have hcb_disj : Disjoint (Metric.closedBall z δ) (S ∩ V) :=
      Set.disjoint_left.mpr fun w hwb hwSV =>
        hball (Metric.closedBall_subset_ball (half_lt_self hδ0) hwb) (subset_closure hwSV)
    refine ⟨U ∪ Metric.ball z δ, V \ Metric.closedBall z δ,
      hU.union Metric.isOpen_ball, hV.sdiff Metric.isClosed_closedBall, ?_, ?_, ?_, ?_⟩
    · rw [Set.disjoint_left]
      rintro w (hwU | hwb) ⟨hwV, hwnc⟩
      · exact Set.disjoint_left.mp hUV hwU hwV
      · exact hwnc (Metric.ball_subset_closedBall hwb)
    · intro w ⟨hwS, hwne⟩
      by_cases hwz : w = z
      · subst hwz; exact Or.inl (Or.inr (Metric.mem_ball_self hδ))
      · have hwF : w ∉ (F_sep : Set ℂ) := fun h =>
          hwne (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hwz, Finset.mem_coe.mp h⟩))
        rcases hcov ⟨hwS, hwF⟩ with hwU | hwV
        · exact Or.inl (Or.inl hwU)
        · exact Or.inr ⟨hwV, Set.disjoint_right.mp hcb_disj ⟨hwS, hwV⟩⟩
    · intro w ⟨hwA, hwS, hwne⟩
      have hwz : w ≠ z := fun heq => hzA (heq ▸ hwA)
      have hwF : w ∉ (F_sep : Set ℂ) := fun h =>
        hwne (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hwz, Finset.mem_coe.mp h⟩))
      exact Or.inl (hA ⟨hwA, hwS, hwF⟩)
    · intro w ⟨hwB, hwS, hwne⟩
      have hwz : w ≠ z := fun heq => hzB (heq ▸ hwB)
      have hwF : w ∉ (F_sep : Set ℂ) := fun h =>
        hwne (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hwz, Finset.mem_coe.mp h⟩))
      have hwV : w ∈ V := hB ⟨hwB, hwS, hwF⟩
      exact ⟨hwV, Set.disjoint_right.mp hcb_disj ⟨hwS, hwV⟩⟩

private lemma finSepSet_erase_of_mem_KSet_open
    {X_c : ℝ → ℂ} (hX : Continuous X_c) {u : ℝ} (hu : 0 ≤ u)
    {A B : Set ℂ} (hAo : IsOpen A) (hBo : IsOpen B) (hAB : Disjoint A B)
    {F_sep : Finset ℂ} {z : ℂ}
    (hzK : z ∈ KSet (X_c '' Set.Icc (0 : ℝ) u))
    (hsep : FinSepSet (X_c '' Set.Icc (0 : ℝ) u) A B F_sep) :
    FinSepSet (X_c '' Set.Icc (0 : ℝ) u) A B (F_sep.erase z) := by
  by_cases hzA : z ∈ A
  · set S : Set ℂ := X_c '' Set.Icc (0 : ℝ) u
    rcases hsep with ⟨U, V, hU, hV, hUV, hcov, hA, hB⟩
    have hFcl : IsClosed (F_sep : Set ℂ) := (Finset.finite_toSet F_sep).isClosed
    set U0 : Set ℂ := U \ (F_sep : Set ℂ)
    set V0 : Set ℂ := V \ (F_sep : Set ℂ)
    have hU0 : IsOpen U0 := hU.sdiff hFcl
    have hV0 : IsOpen V0 := hV.sdiff hFcl
    have hUV0 : Disjoint U0 V0 := hUV.mono Set.sdiff_subset Set.sdiff_subset
    have hzB : z ∉ B := Set.disjoint_left.mp hAB hzA
    have hA_disj_SV0 : Disjoint A (S ∩ V0) := by
      rw [Set.disjoint_left]
      intro w hwA ⟨hwS, hwV, hwF⟩
      exact Set.disjoint_left.mp hUV (hA ⟨hwA, hwS, hwF⟩) hwV
    obtain ⟨δ0, hδ0, hball⟩ := Metric.isOpen_iff.mp hAo z hzA
    set δ : ℝ := δ0 / 2
    have hδ : 0 < δ := half_pos hδ0
    have hcb_disj : Disjoint (Metric.closedBall z δ) (S ∩ V0) :=
      hA_disj_SV0.mono_left ((Metric.closedBall_subset_ball (half_lt_self hδ0)).trans hball)
    refine ⟨U0 ∪ Metric.ball z δ, V0 \ Metric.closedBall z δ,
      hU0.union Metric.isOpen_ball, hV0.sdiff Metric.isClosed_closedBall, ?_, ?_, ?_, ?_⟩
    · rw [Set.disjoint_left]
      rintro w (hwU | hwb) ⟨hwV, hwnc⟩
      · exact Set.disjoint_left.mp hUV0 hwU hwV
      · exact hwnc (Metric.ball_subset_closedBall hwb)
    · intro w ⟨hwS, hwne⟩
      by_cases hwz : w = z
      · subst hwz; exact Or.inl (Or.inr (Metric.mem_ball_self hδ))
      · have hwF : w ∉ (F_sep : Set ℂ) := fun h =>
          hwne (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hwz, Finset.mem_coe.mp h⟩))
        rcases hcov ⟨hwS, hwF⟩ with hwU | hwV
        · exact Or.inl (Or.inl ⟨hwU, hwF⟩)
        · exact Or.inr ⟨⟨hwV, hwF⟩, Set.disjoint_right.mp hcb_disj ⟨hwS, hwV, hwF⟩⟩
    · intro w ⟨hwA, hwS, hwne⟩
      by_cases hwz : w = z
      · subst hwz; exact Or.inr (Metric.mem_ball_self hδ)
      · have hwF : w ∉ (F_sep : Set ℂ) := fun h =>
          hwne (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hwz, Finset.mem_coe.mp h⟩))
        exact Or.inl ⟨hA ⟨hwA, hwS, hwF⟩, hwF⟩
    · intro w ⟨hwB, hwS, hwne⟩
      have hwz : w ≠ z := fun heq => hzB (heq ▸ hwB)
      have hwF : w ∉ (F_sep : Set ℂ) := fun h =>
        hwne (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hwz, Finset.mem_coe.mp h⟩))
      have hwV : w ∈ V := hB ⟨hwB, hwS, hwF⟩
      exact ⟨⟨hwV, hwF⟩, Set.disjoint_right.mp hcb_disj ⟨hwS, hwV, hwF⟩⟩
  · by_cases hzB : z ∈ B
    · -- Symmetric to the z ∈ A case by swapping A and B
      have hswap : FinSepSet (X_c '' Set.Icc (0 : ℝ) u) B A F_sep := by
        rcases hsep with ⟨U, V, hU, hV, hUV, hcov, hA, hB⟩
        exact ⟨V, U, hV, hU, hUV.symm, fun w hw => (hcov hw).symm, hB, hA⟩
      have hres : FinSepSet (X_c '' Set.Icc (0 : ℝ) u) B A (F_sep.erase z) := by
        set S : Set ℂ := X_c '' Set.Icc (0 : ℝ) u
        rcases hswap with ⟨U, V, hU, hV, hUV, hcov, hA, hB⟩
        have hFcl : IsClosed (F_sep : Set ℂ) := (Finset.finite_toSet F_sep).isClosed
        set U0 : Set ℂ := U \ (F_sep : Set ℂ)
        set V0 : Set ℂ := V \ (F_sep : Set ℂ)
        have hU0 : IsOpen U0 := hU.sdiff hFcl
        have hV0 : IsOpen V0 := hV.sdiff hFcl
        have hUV0 : Disjoint U0 V0 := hUV.mono Set.sdiff_subset Set.sdiff_subset
        have hB_disj_SV0 : Disjoint B (S ∩ V0) := by
          rw [Set.disjoint_left]
          intro w hwB ⟨hwS, hwV, hwF⟩
          exact Set.disjoint_left.mp hUV (hA ⟨hwB, hwS, hwF⟩) hwV
        obtain ⟨δ0, hδ0, hball⟩ := Metric.isOpen_iff.mp hBo z hzB
        set δ : ℝ := δ0 / 2
        have hδ : 0 < δ := half_pos hδ0
        have hcb_disj : Disjoint (Metric.closedBall z δ) (S ∩ V0) :=
          hB_disj_SV0.mono_left ((Metric.closedBall_subset_ball (half_lt_self hδ0)).trans hball)
        refine ⟨U0 ∪ Metric.ball z δ, V0 \ Metric.closedBall z δ,
          hU0.union Metric.isOpen_ball, hV0.sdiff Metric.isClosed_closedBall, ?_, ?_, ?_, ?_⟩
        · rw [Set.disjoint_left]
          rintro w (hwU | hwb) ⟨hwV, hwnc⟩
          · exact Set.disjoint_left.mp hUV0 hwU hwV
          · exact hwnc (Metric.ball_subset_closedBall hwb)
        · intro w ⟨hwS, hwne⟩
          by_cases hwz : w = z
          · subst hwz; exact Or.inl (Or.inr (Metric.mem_ball_self hδ))
          · have hwF : w ∉ (F_sep : Set ℂ) := fun h =>
              hwne (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hwz, Finset.mem_coe.mp h⟩))
            rcases hcov ⟨hwS, hwF⟩ with hwU | hwV
            · exact Or.inl (Or.inl ⟨hwU, hwF⟩)
            · exact Or.inr ⟨⟨hwV, hwF⟩, Set.disjoint_right.mp hcb_disj ⟨hwS, hwV, hwF⟩⟩
        · intro w ⟨hwB, hwS, hwne⟩
          by_cases hwz : w = z
          · subst hwz; exact Or.inr (Metric.mem_ball_self hδ)
          · have hwF : w ∉ (F_sep : Set ℂ) := fun h =>
              hwne (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hwz, Finset.mem_coe.mp h⟩))
            exact Or.inl ⟨hA ⟨hwB, hwS, hwF⟩, hwF⟩
        · intro w ⟨hwA, hwS, hwne⟩
          have hwz : w ≠ z := fun heq => hzA (heq ▸ hwA)
          have hwF : w ∉ (F_sep : Set ℂ) := fun h =>
            hwne (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hwz, Finset.mem_coe.mp h⟩))
          have hwV : w ∈ V := hB ⟨hwA, hwS, hwF⟩
          exact ⟨⟨hwV, hwF⟩, Set.disjoint_right.mp hcb_disj ⟨hwS, hwV, hwF⟩⟩
      rcases hres with ⟨U, V, hU, hV, hUV, hcov, hB, hA⟩
      exact ⟨V, U, hV, hU, hUV.symm, fun w hw => (hcov hw).symm, hA, hB⟩
    · exact finSepSet_erase_of_mem_KSet hX hu hzK hzA hzB hsep

private lemma finSepSet_filter_not_KSet
    {X_c : ℝ → ℂ} (hX : Continuous X_c) {u : ℝ} (hu : 0 ≤ u)
    {A B : Set ℂ} (hAo : IsOpen A) (hBo : IsOpen B) (hAB : Disjoint A B)
    (F_sep : Finset ℂ)
    (hsep : FinSepSet (X_c '' Set.Icc (0 : ℝ) u) A B F_sep) :
    ∃ F' : Finset ℂ, (∀ z ∈ F', z ∉ KSet (X_c '' Set.Icc (0 : ℝ) u)) ∧
      FinSepSet (X_c '' Set.Icc (0 : ℝ) u) A B F' := by
  classical
  set S : Set ℂ := X_c '' Set.Icc (0 : ℝ) u
  suffices h : ∀ k : ℕ, ∀ F : Finset ℂ,
      (F.filter (fun z => z ∈ KSet S)).card = k → FinSepSet S A B F →
      ∃ F' : Finset ℂ, (∀ z ∈ F', z ∉ KSet S) ∧ FinSepSet S A B F' by
    exact h _ F_sep rfl hsep
  intro k
  induction k with
  | zero =>
    intro F hcard hFsep
    refine ⟨F, fun z hz hzK => ?_, hFsep⟩
    have hmem : z ∈ F.filter (fun z => z ∈ KSet S) := Finset.mem_filter.mpr ⟨hz, hzK⟩
    have hpos : 0 < (F.filter (fun z => z ∈ KSet S)).card := Finset.card_pos.mpr ⟨z, hmem⟩
    omega
  | succ k ih =>
    intro F hcard hFsep
    have hne : (F.filter (fun z => z ∈ KSet S)).Nonempty :=
      Finset.card_pos.mp (by omega)
    obtain ⟨z, hz⟩ := hne
    have hzF : z ∈ F := (Finset.mem_filter.mp hz).1
    have hzK : z ∈ KSet S := (Finset.mem_filter.mp hz).2
    have her : FinSepSet S A B (F.erase z) :=
      finSepSet_erase_of_mem_KSet_open hX hu hAo hBo hAB hzK hFsep
    have hfilt : (F.erase z).filter (fun w => w ∈ KSet S) =
        (F.filter (fun w => w ∈ KSet S)).erase z := by
      ext w; simp only [Finset.mem_filter, Finset.mem_erase]; tauto
    have hcard' : ((F.erase z).filter (fun w => w ∈ KSet S)).card = k := by
      rw [hfilt, Finset.card_erase_of_mem hz, hcard]; omega
    exact ih (F.erase z) hcard' her

/-! ### Part 5: Four target corollaries on `DComp`, `RSep`, and `HSep` -/

private lemma finSepSet_mono_AB {S A' A B' B : Set ℂ} {F_sep : Finset ℂ}
    (hA : A' ⊆ A) (hB : B' ⊆ B) (h : FinSepSet S A B F_sep) :
    FinSepSet S A' B' F_sep := by
  rcases h with ⟨U, V, hU, hV, hUV, hcov, hAU, hBV⟩
  exact ⟨U, V, hU, hV, hUV, hcov,
    fun w ⟨hwA', hws⟩ => hAU ⟨hA hwA', hws⟩,
    fun w ⟨hwB', hws⟩ => hBV ⟨hB hwB', hws⟩⟩

private lemma finSepSet_symm {S A B : Set ℂ} {F_sep : Finset ℂ}
    (h : FinSepSet S A B F_sep) : FinSepSet S B A F_sep := by
  rcases h with ⟨U, V, hU, hV, hUV, hcov, hAU, hBV⟩
  exact ⟨V, U, hV, hU, hUV.symm, fun w hw => (hcov hw).symm, hBV, hAU⟩

private lemma RSep_symm {S : Set ℂ} {x y : ℂ} (h : y ∈ RSep S x) : x ∈ RSep S y := by
  rcases h with ⟨hx, hy, hxy⟩
  refine ⟨hy, hx, ?_⟩
  rcases hxy with rfl | hno
  · exact Or.inl rfl
  · right
    rintro r hr n ⟨F_sep, hcard, hsep⟩
    exact hno r hr n ⟨F_sep, hcard, finSepSet_symm hsep⟩

private lemma KSet_mono {S₁ S₂ : Set ℂ} (h : S₁ ⊆ S₂) : KSet S₁ ⊆ KSet S₂ := by
  intro x hx
  refine ⟨h hx.1, ?_⟩
  rintro ⟨y, hyS2, hxfr⟩
  have hyS1 : y ∉ S₁ := fun hy => hyS2 (h hy)
  have hsub : connectedComponentIn S₂ᶜ y ⊆ connectedComponentIn S₁ᶜ y :=
    (isConnected_connectedComponentIn_iff.mpr hyS2).isPreconnected.subset_connectedComponentIn
      (mem_connectedComponentIn hyS2) ((connectedComponentIn_subset S₂ᶜ y).trans
        (Set.compl_subset_compl.mpr h))
  have hxfr1 : x ∈ frontier (connectedComponentIn S₁ᶜ y) :=
    ⟨closure_mono hsub hxfr.1,
      fun hi => connectedComponentIn_subset S₁ᶜ y (interior_subset hi) hx.1⟩
  exact hx.2 ⟨y, hyS1, hxfr1⟩

/-- Every ordinary buried component `DComp f u x` (`x ∈ KSet (T f u)`) is contained in `RSep (T f u) x`. -/
theorem DComp_subset_RSep
    (f : Ω) {u : ℝ} (hu : 0 ≤ u) {x : ℂ} (hx : x ∈ KSet (T f u)) :
    DComp f u x ⊆ RSep (T f u) x := by
  intro y hyD
  have hyK : y ∈ KSet (T f u) := connectedComponentIn_subset _ _ hyD
  refine ⟨hx.1, hyK.1, ?_⟩
  by_cases hxy : x = y
  · exact Or.inl hxy
  · right
    rintro r hr n ⟨F_sep, _, hsep⟩
    set r' : ℝ := min r (dist x y / 2)
    have hr' : 0 < r' := lt_min hr (half_pos (dist_pos.mpr hxy))
    have hdisj : Disjoint (Metric.ball x r') (Metric.ball y r') := by
      rw [Set.disjoint_left]
      intro w hwx hwy
      rw [Metric.mem_ball] at hwx hwy
      have htri := dist_triangle x w y
      rw [dist_comm x w] at htri
      have hle : r' ≤ dist x y / 2 := min_le_right _ _
      linarith
    have hsep' : FinSepSet (T f u) (Metric.ball x r') (Metric.ball y r') F_sep :=
      finSepSet_mono_AB (Metric.ball_subset_ball (min_le_left _ _))
        (Metric.ball_subset_ball (min_le_left _ _)) hsep
    obtain ⟨F', hF'_notK, U, V, hU, hV, hUV, hcov, hAU, hBV⟩ :=
      finSepSet_filter_not_KSet (continuous_X f) hu Metric.isOpen_ball Metric.isOpen_ball hdisj
        F_sep hsep'
    have hK_sub : KSet (T f u) ⊆ T f u \ (F' : Set ℂ) := fun w hw =>
      ⟨hw.1, fun hwF => hF'_notK w (Finset.mem_coe.mp hwF) hw⟩
    have hD_conn : IsConnected (DComp f u x) := isConnected_connectedComponentIn_iff.mpr hx
    have hD_cov : DComp f u x ⊆ U ∪ V :=
      (connectedComponentIn_subset _ _).trans (hK_sub.trans hcov)
    have hxU : x ∈ U := hAU ⟨Metric.mem_ball_self hr', hK_sub hx⟩
    have hyV : y ∈ V := hBV ⟨Metric.mem_ball_self hr', hK_sub hyK⟩
    have hmem := hD_conn.isPreconnected U V hU hV hD_cov
      ⟨x, mem_connectedComponentIn hx, hxU⟩ ⟨y, hyD, hyV⟩
    rcases hmem with ⟨w, _, hwU, hwV⟩
    exact Set.disjoint_left.mp hUV hwU hwV

/-- On buried points `x, y ∈ KSet S`, membership `y ∈ RSep S x` implies equality `RSep S x = RSep S y`. -/
theorem RSep_eq_of_mem_RSep_of_mem_KSet
    {X_c : ℝ → ℂ} (hX : Continuous X_c) {u : ℝ} (hu : 0 ≤ u) {x y : ℂ}
    (hx : x ∈ KSet (X_c '' Set.Icc (0 : ℝ) u))
    (hy : y ∈ KSet (X_c '' Set.Icc (0 : ℝ) u))
    (hxy : y ∈ RSep (X_c '' Set.Icc (0 : ℝ) u) x) :
    RSep (X_c '' Set.Icc (0 : ℝ) u) x = RSep (X_c '' Set.Icc (0 : ℝ) u) y := by
  set S : Set ℂ := X_c '' Set.Icc (0 : ℝ) u
  have hsub : ∀ {a b : ℂ}, a ∈ KSet S → b ∈ RSep S a → RSep S a ⊆ RSep S b := by
    intro a b haK hab z hz
    refine ⟨hab.2.1, hz.2.1, ?_⟩
    by_cases hbz : b = z
    · exact Or.inl hbz
    · by_cases hab_eq : a = b
      · subst hab_eq; exact hz.2.2
      · by_cases haz_eq : a = z
        · subst haz_eq; exact (RSep_symm hab).2.2
        · right
          rintro r hr n ⟨F_sep, _, hsep⟩
          set r' : ℝ := min r (dist b z / 2)
          have hr' : 0 < r' := lt_min hr (half_pos (dist_pos.mpr hbz))
          have hdisj : Disjoint (Metric.ball b r') (Metric.ball z r') := by
            rw [Set.disjoint_left]
            intro w hwb hwz
            rw [Metric.mem_ball] at hwb hwz
            have htri := dist_triangle b w z
            rw [dist_comm b w] at htri
            have hle : r' ≤ dist b z / 2 := min_le_right _ _
            linarith
          have hsep' : FinSepSet S (Metric.ball b r') (Metric.ball z r') F_sep :=
            finSepSet_mono_AB (Metric.ball_subset_ball (min_le_left _ _))
              (Metric.ball_subset_ball (min_le_left _ _)) hsep
          obtain ⟨F', hF'_notK, U, V, hU, hV, hUV, hcov, hBU, hZV⟩ :=
            finSepSet_filter_not_KSet hX hu Metric.isOpen_ball Metric.isOpen_ball hdisj F_sep hsep'
          have ha_notF : a ∉ (F' : Set ℂ) := fun h => hF'_notK a (Finset.mem_coe.mp h) haK
          rcases hcov ⟨haK.1, ha_notF⟩ with haU | haV
          · obtain ⟨ρ, hρ, hballU⟩ := Metric.isOpen_iff.mp hU a haU
            set δ : ℝ := min ρ r'
            have hδ : 0 < δ := lt_min hρ hr'
            have hsep_az : FinSep S (Metric.ball a δ) (Metric.ball z δ) (F'.card + 1) :=
              ⟨F', Nat.lt_succ_self _, U, V, hU, hV, hUV, hcov,
                fun w ⟨hwb, _⟩ => hballU (Metric.ball_subset_ball (min_le_left _ _) hwb),
                fun w ⟨hwb, hws⟩ => hZV ⟨Metric.ball_subset_ball (min_le_right _ _) hwb, hws⟩⟩
            exact (hz.2.2.resolve_left haz_eq) δ hδ (F'.card + 1) hsep_az
          · obtain ⟨ρ, hρ, hballV⟩ := Metric.isOpen_iff.mp hV a haV
            set δ : ℝ := min ρ r'
            have hδ : 0 < δ := lt_min hρ hr'
            have hsep_ab : FinSep S (Metric.ball a δ) (Metric.ball b δ) (F'.card + 1) :=
              ⟨F', Nat.lt_succ_self _, V, U, hV, hU, hUV.symm, fun w hw => (hcov hw).symm,
                fun w ⟨hwb, _⟩ => hballV (Metric.ball_subset_ball (min_le_left _ _) hwb),
                fun w ⟨hwb, hws⟩ => hBU ⟨Metric.ball_subset_ball (min_le_right _ _) hwb, hws⟩⟩
            exact (hab.2.2.resolve_left hab_eq) δ hδ (F'.card + 1) hsep_ab
  exact Set.Subset.antisymm (hsub hx hxy) (hsub hy (RSep_symm hxy))

/-- If `X f u ∈ DComp f v (X f s)` (`0 ≤ v ≤ w`, `X f s ∈ KSet (T f v)`), then `HSep f w u = HSep f w s`
    and `X f u ∈ KSet (T f w)`. -/
theorem HSep_eq_of_mem_DComp
    (f : Ω) {v w : ℝ} (hv : 0 ≤ v) (hvw : v ≤ w) {s u : ℝ}
    (hsK : X f s ∈ KSet (T f v)) (huD : X f u ∈ DComp f v (X f s)) :
    HSep f w u = HSep f w s ∧ X f u ∈ KSet (T f w) := by
  have hT_sub : T f v ⊆ T f w := Set.image_mono (Set.Icc_subset_Icc_right hvw)
  have hK_sub : KSet (T f v) ⊆ KSet (T f w) := KSet_mono hT_sub
  have hD_sub : DComp f v (X f s) ⊆ DComp f w (X f s) :=
    (isConnected_connectedComponentIn_iff.mpr hsK).isPreconnected.subset_connectedComponentIn
      (mem_connectedComponentIn hsK) ((connectedComponentIn_subset _ _).trans hK_sub)
  have huDw : X f u ∈ DComp f w (X f s) := hD_sub huD
  have hsKw : X f s ∈ KSet (T f w) := hK_sub hsK
  have huKw : X f u ∈ KSet (T f w) := connectedComponentIn_subset _ _ huDw
  have hu_mem : X f u ∈ RSep (T f w) (X f s) :=
    DComp_subset_RSep f (hv.trans hvw) hsKw huDw
  have heq : RSep (T f w) (X f s) = RSep (T f w) (X f u) :=
    RSep_eq_of_mem_RSep_of_mem_KSet (continuous_X f) (hv.trans hvw) hsKw huKw hu_mem
  exact ⟨heq.symm, huKw⟩

/-- Distinct `RSep` classes of two buried points `x, y ∈ KSet S` have finite intersection. -/
theorem finite_inter_RSep_of_ne
    {X_c : ℝ → ℂ} (hX : Continuous X_c) {u : ℝ} (hu : 0 ≤ u) {x y : ℂ}
    (hx : x ∈ KSet (X_c '' Set.Icc (0 : ℝ) u))
    (hy : y ∈ KSet (X_c '' Set.Icc (0 : ℝ) u))
    (hne : RSep (X_c '' Set.Icc (0 : ℝ) u) x ≠ RSep (X_c '' Set.Icc (0 : ℝ) u) y) :
    (RSep (X_c '' Set.Icc (0 : ℝ) u) x ∩ RSep (X_c '' Set.Icc (0 : ℝ) u) y).Finite := by
  set S : Set ℂ := X_c '' Set.Icc (0 : ℝ) u
  have hnot_mem : y ∉ RSep S x := fun h => hne (RSep_eq_of_mem_RSep_of_mem_KSet hX hu hx hy h)
  have hxy_ne : x ≠ y := fun h => hne (h ▸ rfl)
  have hex_sep : ∃ r > 0, ∃ F_sep : Finset ℂ, FinSepSet S (Metric.ball x r) (Metric.ball y r) F_sep := by
    by_contra hno
    push Not at hno
    apply hnot_mem
    refine ⟨hx.1, hy.1, Or.inr fun r hr n ⟨F_sep, _, hsep⟩ => hno r hr F_sep hsep⟩
  obtain ⟨r, hr, F_sep, U, V, hU, hV, hUV, hcov, hAU, hBV⟩ := hex_sep
  refine (Finset.finite_toSet F_sep).subset fun p ⟨hpx, hpy⟩ => ?_
  by_contra hpF
  have hpx_ne : x ≠ p := fun h => hnot_mem (RSep_symm (h ▸ hpy))
  have hpy_ne : y ≠ p := fun h => hnot_mem (h ▸ hpx)
  rcases hcov ⟨hpx.2.1, hpF⟩ with hpU | hpV
  · obtain ⟨ρ, hρ, hballU⟩ := Metric.isOpen_iff.mp hU p hpU
    set δ : ℝ := min ρ r
    have hδ : 0 < δ := lt_min hρ hr
    have hsep_yp : FinSep S (Metric.ball y δ) (Metric.ball p δ) (F_sep.card + 1) :=
      ⟨F_sep, Nat.lt_succ_self _, V, U, hV, hU, hUV.symm, fun w hw => (hcov hw).symm,
        fun w ⟨hwb, hws⟩ => hBV ⟨Metric.ball_subset_ball (min_le_right _ _) hwb, hws⟩,
        fun w ⟨hwb, _⟩ => hballU (Metric.ball_subset_ball (min_le_left _ _) hwb)⟩
    exact (hpy.2.2.resolve_left hpy_ne) δ hδ (F_sep.card + 1) hsep_yp
  · obtain ⟨ρ, hρ, hballV⟩ := Metric.isOpen_iff.mp hV p hpV
    set δ : ℝ := min ρ r
    have hδ : 0 < δ := lt_min hρ hr
    have hsep_xp : FinSep S (Metric.ball x δ) (Metric.ball p δ) (F_sep.card + 1) :=
      ⟨F_sep, Nat.lt_succ_self _, U, V, hU, hV, hUV, hcov,
        fun w ⟨hwb, hws⟩ => hAU ⟨Metric.ball_subset_ball (min_le_right _ _) hwb, hws⟩,
        fun w ⟨hwb, _⟩ => hballV (Metric.ball_subset_ball (min_le_left _ _) hwb)⟩
    exact (hpx.2.2.resolve_left hpx_ne) δ hδ (F_sep.card + 1) hsep_xp

end

end Conjectures.BrownianBuriedPoints.FrozenTargets
