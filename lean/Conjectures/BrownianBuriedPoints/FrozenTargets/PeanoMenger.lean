import Conjectures.BrownianBuriedPoints.FrozenTargets.ArcExtract

namespace Conjectures.BrownianBuriedPoints.FrozenTargets

open Set Topology Filter
open Conjectures.BrownianBuriedPoints.ExcursionsBrownianBase
open scoped Classical

noncomputable section

/-! ### Part 3: Peano Menger n-arc theorem -/

private lemma mem_closure_of_path_Ico {τ : ℝ → ℂ} {W : Set ℂ}
    (hτ : ContinuousOn τ I_unit) (hW : ∀ s ∈ Set.Ico (0 : ℝ) 1, τ s ∈ W) :
    τ 1 ∈ closure W := by
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨δ, hδ, hδ_spec⟩ := Metric.continuousOn_iff.mp hτ 1 one_mem_I_unit ε hε
  set s : ℝ := max (0 : ℝ) (1 - δ / 2)
  have hs0 : 0 ≤ s := le_max_left _ _
  have hs1 : s < 1 := max_lt zero_lt_one (by linarith)
  have hsI : s ∈ I_unit := ⟨hs0, hs1.le⟩
  refine ⟨τ s, hW s ⟨hs0, hs1⟩, ?_⟩
  rw [dist_comm]
  refine hδ_spec s hsI ?_
  rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hs1.le)]
  have : 1 - δ / 2 ≤ s := le_max_right _ _
  linarith

private lemma mem_closure_of_path_Ioc {τ : ℝ → ℂ} {W : Set ℂ}
    (hτ : ContinuousOn τ I_unit) (hW : ∀ s ∈ Set.Ioc (0 : ℝ) 1, τ s ∈ W) :
    τ 0 ∈ closure W := by
  have h1 := mem_closure_of_path_Ico (pathRev_continuousOn hτ) (fun s hs => by
    exact hW (1 - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩)
  simpa [pathRev] using h1

/-- Trim an injective arc from `A` to `B` so its interior `(0, 1)` misses `A ∪ B`. -/
private lemma trim_arc {A B : Set ℂ} (hA : IsClosed A) (hB : IsClosed B) (hAB : Disjoint A B)
    {γ : ℝ → ℂ} (hγc : ContinuousOn γ I_unit) (hγinj : Set.InjOn γ I_unit)
    (hγ0 : γ 0 ∈ A) (hγ1 : γ 1 ∈ B) :
    ∃ γ' : ℝ → ℂ, ContinuousOn γ' I_unit ∧ Set.InjOn γ' I_unit ∧
      γ' '' I_unit ⊆ γ '' I_unit ∧ γ' 0 ∈ A ∧ γ' 1 ∈ B ∧
      ∀ t ∈ Set.Ioo (0 : ℝ) 1, γ' t ∉ A ∧ γ' t ∉ B := by
  set SB : Set ℝ := {t ∈ I_unit | γ t ∈ B}
  have hSB_cl : IsClosed SB := hγc.preimage_isClosed_of_isClosed isClosed_Icc hB
  have hSB_ne : SB.Nonempty := ⟨1, one_mem_I_unit, hγ1⟩
  have hSB_bdd : BddBelow SB := ⟨0, fun _ ht => ht.1.1⟩
  set tB : ℝ := sInf SB
  have htB_mem : tB ∈ SB := hSB_cl.csInf_mem hSB_ne hSB_bdd
  have htB_pos : 0 < tB := by
    refine lt_of_le_of_ne htB_mem.1.1 ?_
    intro h0
    have h0B : γ 0 ∈ B := h0 ▸ htB_mem.2
    exact Set.disjoint_left.mp hAB hγ0 h0B
  set SA : Set ℝ := {t ∈ Set.Icc (0 : ℝ) tB | γ t ∈ A}
  have hSA_cl : IsClosed SA :=
    (hγc.mono fun (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) tB) =>
      ⟨ht.1, ht.2.trans htB_mem.1.2⟩).preimage_isClosed_of_isClosed
      isClosed_Icc hA
  have hSA_ne : SA.Nonempty := ⟨0, ⟨le_rfl, htB_pos.le⟩, hγ0⟩
  have hSA_bdd : BddAbove SA := ⟨tB, fun _ ht => ht.1.2⟩
  set tA : ℝ := sSup SA
  have htA_mem : tA ∈ SA := hSA_cl.csSup_mem hSA_ne hSA_bdd
  have htA_lt_tB : tA < tB := by
    refine lt_of_le_of_ne htA_mem.1.2 ?_
    intro heq
    have : γ tB ∈ A := heq ▸ htA_mem.2
    exact Set.disjoint_left.mp hAB this htB_mem.2
  have htA_I : tA ∈ I_unit := ⟨htA_mem.1.1, htA_mem.1.2.trans htB_mem.1.2⟩
  refine ⟨pathSub γ tA tB, pathSub_continuousOn htA_I htB_mem.1 hγc, ?_, ?_, ?_, ?_, ?_⟩
  · intro s hs t ht heq
    have hs' : (1 - s) * tA + s * tB ∈ I_unit :=
      ⟨by nlinarith [hs.1, hs.2, htA_I.1, htB_mem.1.1],
       by nlinarith [hs.1, hs.2, htA_I.2, htB_mem.1.2]⟩
    have ht' : (1 - t) * tA + t * tB ∈ I_unit :=
      ⟨by nlinarith [ht.1, ht.2, htA_I.1, htB_mem.1.1],
       by nlinarith [ht.1, ht.2, htA_I.2, htB_mem.1.2]⟩
    have hlin : (1 - s) * tA + s * tB = (1 - t) * tA + t * tB := hγinj hs' ht' heq
    have hmul : (s - t) * (tB - tA) = 0 := by linarith
    have hst : s - t = 0 := (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr htA_lt_tB.ne')
    linarith
  · rintro _ ⟨s, hs, rfl⟩
    exact ⟨(1 - s) * tA + s * tB,
      ⟨by nlinarith [hs.1, hs.2, htA_I.1, htB_mem.1.1],
       by nlinarith [hs.1, hs.2, htA_I.2, htB_mem.1.2]⟩, rfl⟩
  · rw [pathSub_zero]; exact htA_mem.2
  · rw [pathSub_one]; exact htB_mem.2
  · intro s hs
    set r : ℝ := (1 - s) * tA + s * tB
    have hrtA : tA < r := by dsimp [r]; nlinarith [hs.1]
    have hrtB : r < tB := by dsimp [r]; nlinarith [hs.2]
    have hrI : r ∈ I_unit := ⟨htA_I.1.trans hrtA.le, hrtB.le.trans htB_mem.1.2⟩
    refine ⟨fun hrA => ?_, fun hrB => ?_⟩
    · have hrSA : r ∈ SA := ⟨⟨hrI.1, hrtB.le⟩, hrA⟩
      exact not_lt_of_ge (le_csSup hSA_bdd hrSA) hrtA
    · have hrSB : r ∈ SB := ⟨hrI, hrB⟩
      exact not_lt_of_ge (csInf_le hSB_bdd hrSB) hrtB

/-- First-hit point of a closed set `K` along a path `σ` starting outside `K` and ending in `K`. -/
private lemma first_hit_closed {S K : Set ℂ} (hK : IsClosed K) {σ : ℝ → ℂ}
    (hσc : ContinuousOn σ I_unit) (hσS : Set.MapsTo σ I_unit S)
    (h0 : σ 0 ∉ K) (h1 : σ 1 ∈ K) :
    ∃ τ : ℝ → ℂ, ContinuousOn τ I_unit ∧ τ 0 = σ 0 ∧ τ 1 ∈ K ∧
      τ '' I_unit ⊆ σ '' I_unit ∧
      (∀ s ∈ Set.Ico (0 : ℝ) 1, τ s ∈ pathComp (S \ K) (σ 0)) ∧
      τ 1 ∈ closure (pathComp (S \ K) (σ 0)) := by
  set T : Set ℝ := {t ∈ I_unit | σ t ∈ K}
  have hT_cl : IsClosed T := hσc.preimage_isClosed_of_isClosed isClosed_Icc hK
  have hT_ne : T.Nonempty := ⟨1, one_mem_I_unit, h1⟩
  have hT_bdd : BddBelow T := ⟨0, fun _ ht => ht.1.1⟩
  set t0 : ℝ := sInf T
  have ht0_mem : t0 ∈ T := hT_cl.csInf_mem hT_ne hT_bdd
  have ht0_pos : 0 < t0 := by
    refine lt_of_le_of_ne ht0_mem.1.1 ?_
    intro heq
    exact h0 (heq ▸ ht0_mem.2)
  set τ : ℝ → ℂ := pathSub σ 0 t0
  have hτc : ContinuousOn τ I_unit := pathSub_continuousOn zero_mem_I_unit ht0_mem.1 hσc
  have hτ0 : τ 0 = σ 0 := pathSub_zero σ 0 t0
  have hτ1 : τ 1 = σ t0 := pathSub_one σ 0 t0
  have hτIco : ∀ s ∈ Set.Ico (0 : ℝ) 1, τ s ∈ pathComp (S \ K) (σ 0) := by
    intro s hs
    refine ⟨pathSub τ 0 s, pathSub_continuousOn zero_mem_I_unit ⟨hs.1, hs.2.le⟩ hτc, ?_, ?_, ?_⟩
    · intro r hr
      have hr0 : 0 ≤ r * s * t0 := mul_nonneg (mul_nonneg hr.1 hs.1) ht0_pos.le
      have hr_lt : r * s * t0 < t0 := by
        have hrs : r * s < 1 := by nlinarith [hr.1, hr.2, hs.1, hs.2]
        nlinarith
      have hval : pathSub τ 0 s r = σ (r * s * t0) := by
        simp only [τ, pathSub]
        congr 1; ring
      rw [hval]
      refine ⟨hσS ⟨hr0, hr_lt.le.trans ht0_mem.1.2⟩, fun hKmem => ?_⟩
      exact not_lt_of_ge (csInf_le hT_bdd ⟨⟨hr0, hr_lt.le.trans ht0_mem.1.2⟩, hKmem⟩) hr_lt
    · rw [pathSub_zero, hτ0]
    · rw [pathSub_one]
  refine ⟨τ, hτc, hτ0, hτ1 ▸ ht0_mem.2, ?_, hτIco, mem_closure_of_path_Ico hτc hτIco⟩
  rintro _ ⟨s, hs, rfl⟩
  exact ⟨(1 - s) * 0 + s * t0,
    ⟨by nlinarith [hs.1, ht0_pos], by nlinarith [hs.1, hs.2, ht0_mem.1.2]⟩, rfl⟩

/-- Small ball around `γ i t` avoids all other arcs `γ j` (`j ≠ i`) and any closed subset `C` of
    `I_unit` not containing `t`. -/
private lemma exists_ball_inter_Gamma_subset {n : ℕ} {γ : Fin n → ℝ → ℂ}
    (hγc : ∀ i, ContinuousOn (γ i) I_unit)
    (hγinj : ∀ i, Set.InjOn (γ i) I_unit)
    (hγdisj : ∀ i j, i ≠ j → Disjoint (γ i '' I_unit) (γ j '' I_unit))
    {i : Fin n} {t : ℝ} (ht : t ∈ I_unit) {C : Set ℝ} (hC : IsClosed C) (htC : t ∉ C) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ z ∈ (⋃ j : Fin n, γ j '' I_unit) ∩ Metric.ball (γ i t) δ,
        ∃ s ∈ I_unit, s ∉ C ∧ z = γ i s := by
  let Bad : Set ℂ :=
    (γ i '' (I_unit ∩ C)) ∪ (⋃ j ∈ Finset.univ.erase i, γ j '' I_unit)
  have hBad_cl : IsClosed Bad := by
    refine IsClosed.union ?_ ?_
    · exact ((isCompact_Icc.inter_right hC).image_of_continuousOn
        ((hγc i).mono Set.inter_subset_left)).isClosed
    · refine isClosed_biUnion_finset fun j _ => ?_
      exact (isCompact_Icc.image_of_continuousOn (hγc j)).isClosed
  have hnotBad : γ i t ∉ Bad := by
    rintro (⟨s, ⟨hsI, hsC⟩, heq⟩ | hmem)
    · have : s = t := hγinj i hsI ht heq
      exact htC (this ▸ hsC)
    · simp only [Set.mem_iUnion, Finset.mem_erase, Finset.mem_univ, and_true] at hmem
      rcases hmem with ⟨j, hji, hzj⟩
      exact Set.disjoint_left.mp (hγdisj i j hji.symm) ⟨t, ht, rfl⟩ hzj
  obtain ⟨δ, hδ, hδ_sub⟩ := Metric.isOpen_iff.mp hBad_cl.isOpen_compl (γ i t) hnotBad
  refine ⟨δ, hδ, fun z ⟨hzΓ, hzball⟩ => ?_⟩
  rcases Set.mem_iUnion.mp hzΓ with ⟨j, s, hsI, rfl⟩
  by_cases hji : j = i
  · subst hji
    refine ⟨s, hsI, fun hsC => ?_, rfl⟩
    exact hδ_sub hzball (Or.inl ⟨s, ⟨hsI, hsC⟩, rfl⟩)
  · exfalso
    refine hδ_sub hzball (Or.inr ?_)
    simp only [Set.mem_iUnion, Finset.mem_erase, Finset.mem_univ, and_true]
    exact ⟨j, hji, s, hsI, rfl⟩

/-- Local accessibility: if `γ i t ∈ closure W` for a path-component `W` of `S \ Γ`, then for
    every `ε > 0` there is a bridge starting in `W`, staying in `W` on `[0, 1)`, and ending at
    `γ i t'` with `|t' - t| < ε`. -/
private lemma local_access_Gamma {X_c : ℝ → ℂ} (hX : Continuous X_c) {u : ℝ} (hu : 0 ≤ u)
    {n : ℕ} {γ : Fin n → ℝ → ℂ}
    (hγc : ∀ i, ContinuousOn (γ i) I_unit)
    (hγinj : ∀ i, Set.InjOn (γ i) I_unit)
    (hγS : ∀ i, Set.MapsTo (γ i) I_unit (X_c '' Set.Icc (0 : ℝ) u))
    (hγdisj : ∀ i j, i ≠ j → Disjoint (γ i '' I_unit) (γ j '' I_unit))
    {W : Set ℂ} (hW : IsPathComp ((X_c '' Set.Icc (0 : ℝ) u) \ (⋃ j : Fin n, γ j '' I_unit)) W)
    {i : Fin n} {t : ℝ} (ht : t ∈ I_unit) (hclos : γ i t ∈ closure W)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ t' ∈ I_unit, |t' - t| < ε ∧
      ∃ τ : ℝ → ℂ, ContinuousOn τ I_unit ∧ τ 0 ∈ W ∧ τ 1 = γ i t' ∧
        ∀ s ∈ Set.Ico (0 : ℝ) 1, τ s ∈ W := by
  set S := X_c '' Set.Icc (0 : ℝ) u
  set Γ := ⋃ j : Fin n, γ j '' I_unit
  have hΓcl : IsClosed Γ :=
    isClosed_iUnion_of_finite fun j => (isCompact_Icc.image_of_continuousOn (hγc j)).isClosed
  set C : Set ℝ := (Set.Ioo (t - ε) (t + ε))ᶜ
  have hCcl : IsClosed C := isOpen_Ioo.isClosed_compl
  have htC : t ∉ C := fun h => h ⟨by linarith, by linarith⟩
  obtain ⟨δ₁, hδ₁, hδ₁_sub⟩ := exists_ball_inter_Gamma_subset hγc hγinj hγdisj ht hCcl htC
  obtain ⟨N, δ₂, hδ₂, hNsub, hballN, hNpath⟩ := peano_local_path_nhds hX hu (hγS i ht) hδ₁
  obtain ⟨w, hwW, hwd⟩ := Metric.mem_closure_iff.mp hclos δ₂ hδ₂
  rcases hW with ⟨xW, hxWO, rfl⟩
  have hwO : w ∈ S \ Γ := hwW.right_mem
  have hwN : w ∈ N := hballN ⟨hwO.1, by rwa [Metric.mem_ball, dist_comm]⟩
  obtain ⟨σ, hσc, hσN, hσ0, hσ1⟩ := (hNpath w hwN).symm
  have hσS : Set.MapsTo σ I_unit S := hσN.mono_right fun z hz => (hNsub hz).1
  have hσ0not : σ 0 ∉ Γ := hσ0 ▸ hwO.2
  have hσ1in : σ 1 ∈ Γ := hσ1 ▸ Set.mem_iUnion.mpr ⟨i, t, ht, rfl⟩
  obtain ⟨τ, hτc, hτ0, hτ1Γ, hτsub, hτIco, _⟩ := first_hit_closed hΓcl hσc hσS hσ0not hσ1in
  have hτ1N : τ 1 ∈ N := by
    rcases hτsub ⟨1, one_mem_I_unit, rfl⟩ with ⟨s, hs, hs_eq⟩
    rw [← hs_eq]
    exact hσN hs
  obtain ⟨t', ht'I, ht'notC, hτ1eq⟩ := hδ₁_sub (τ 1) ⟨hτ1Γ, (hNsub hτ1N).2⟩
  have habs : |t' - t| < ε := by
    have ht'Ioo : t' ∈ Set.Ioo (t - ε) (t + ε) := by
      by_contra hnot
      exact ht'notC hnot
    rw [abs_lt]
    exact ⟨by linarith [ht'Ioo.1], by linarith [ht'Ioo.2]⟩
  have hpeq : pathComp (S \ Γ) (σ 0) = pathComp (S \ Γ) xW := by
    rw [hσ0]
    exact pathComp_eq_of_mem hwW
  refine ⟨t', ht'I, habs, τ, hτc, hτ0.symm ▸ hσ0.symm ▸ hwW, hτ1eq, fun s hs => ?_⟩
  rw [← hpeq]
  exact hτIco s hs

/-- Alternating-trail reachability of path-components of `S \ Γ` from `A`. -/
private inductive ReachComp {n : ℕ} (O A : Set ℂ) (γ : Fin n → ℝ → ℂ) : Set ℂ → Prop
  | base {W : Set ℂ} (hW : IsPathComp O W) (hA : (W ∩ A).Nonempty) : ReachComp O A γ W
  | step {W W' : Set ℂ} (hW : ReachComp O A γ W) (hW' : IsPathComp O W')
      {i : Fin n} {a b : ℝ} (ha : a ∈ I_unit) (hb : b ∈ I_unit) (hab : a < b)
      (hWb : γ i b ∈ closure W) (hW'a : γ i a ∈ closure W') : ReachComp O A γ W'

private lemma ReachComp.isPathComp {n : ℕ} {O A : Set ℂ} {γ : Fin n → ℝ → ℂ} {W : Set ℂ}
    (h : ReachComp O A γ W) : IsPathComp O W := by
  cases h with
  | base hW _ => exact hW
  | step _ hW' _ _ _ _ _ => exact hW'

/-- Subcase 1 of Menger inductive step: if no reachable component meets `B`, construct a finite
    separator of cardinality `≤ n < n + 1`. -/
private lemma finSep_of_no_reachComp_inter_B
    {X_c : ℝ → ℂ} (hX : Continuous X_c) {u : ℝ} (hu : 0 ≤ u)
    {A B : Set ℂ} (hAB : Disjoint A B)
    {n : ℕ} {γ : Fin n → ℝ → ℂ}
    (hγc : ∀ i, ContinuousOn (γ i) I_unit)
    (hγinj : ∀ i, Set.InjOn (γ i) I_unit)
    (hγS : ∀ i, Set.MapsTo (γ i) I_unit (X_c '' Set.Icc (0 : ℝ) u))
    (hγ0 : ∀ i, γ i 0 ∈ A)
    (hγ1 : ∀ i, γ i 1 ∈ B)
    (hγint : ∀ i, ∀ t ∈ Set.Ioo (0 : ℝ) 1, γ i t ∉ A ∧ γ i t ∉ B)
    (hγdisj : ∀ i j, i ≠ j → Disjoint (γ i '' I_unit) (γ j '' I_unit))
    (hnoB : ∀ W, ReachComp ((X_c '' Set.Icc (0 : ℝ) u) \ (⋃ j : Fin n, γ j '' I_unit)) A γ W →
      Disjoint W B) :
    FinSep (X_c '' Set.Icc (0 : ℝ) u) A B (n + 1) := by
  set S := X_c '' Set.Icc (0 : ℝ) u
  set Γ := ⋃ j : Fin n, γ j '' I_unit
  set O := S \ Γ
  have hΓcl : IsClosed Γ :=
    isClosed_iUnion_of_finite fun j => (isCompact_Icc.image_of_continuousOn (hγc j)).isClosed
  let Tset (i : Fin n) : Set ℝ :=
    insert (0 : ℝ) {b ∈ I_unit | ∃ W, ReachComp O A γ W ∧ γ i b ∈ closure W}
  let tstar (i : Fin n) : ℝ := sSup (Tset i)
  have hT_ne : ∀ i, (Tset i).Nonempty := fun _ => ⟨0, Or.inl rfl⟩
  have hT_bdd : ∀ i, BddAbove (Tset i) := by
    intro i
    refine ⟨1, ?_⟩
    rintro b (rfl | ⟨hb, _⟩)
    · exact zero_le_one
    · exact hb.2
  have htstar_I : ∀ i, tstar i ∈ I_unit := by
    intro i
    refine ⟨le_csSup (hT_bdd i) (Or.inl rfl), csSup_le (hT_ne i) ?_⟩
    rintro b (rfl | ⟨hb, _⟩)
    · exact zero_le_one
    · exact hb.2
  let F_sep : Finset ℂ := Finset.univ.image (fun i : Fin n => γ i (tstar i))
  have hF_card : F_sep.card < n + 1 := by
    calc F_sep.card ≤ Finset.univ.card := Finset.card_image_le
      _ = n := by simp
      _ < n + 1 := Nat.lt_succ_self n
  have hF_sub_Γ : (F_sep : Set ℂ) ⊆ Γ := by
    intro z hz
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hz) with ⟨i, _, rfl⟩
    exact Set.mem_iUnion.mpr ⟨i, tstar i, htstar_I i, rfl⟩
  set U₀ : Set ℂ :=
    (⋃ (W : Set ℂ) (_ : ReachComp O A γ W), W) ∪ (⋃ i : Fin n, γ i '' Set.Ico (0 : ℝ) (tstar i))
  set V₀ : Set ℂ := (S \ (F_sep : Set ℂ)) \ U₀
  have hU₀_sub : U₀ ⊆ S \ (F_sep : Set ℂ) := by
    intro z hz
    rcases hz with hzW | hzγ
    · simp only [Set.mem_iUnion] at hzW
      rcases hzW with ⟨W, hWR, hzW⟩
      rcases hWR.isPathComp with ⟨x, _, rfl⟩
      have hzO : z ∈ O := pathComp_subset hzW
      exact ⟨hzO.1, fun hzF => hzO.2 (hF_sub_Γ hzF)⟩
    · simp only [Set.mem_iUnion] at hzγ
      rcases hzγ with ⟨i, s, hs, rfl⟩
      have hsI : s ∈ I_unit := ⟨hs.1, hs.2.le.trans (htstar_I i).2⟩
      refine ⟨hγS i hsI, fun hzF => ?_⟩
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hzF) with ⟨j, _, hjeq⟩
      by_cases hij : j = i
      · subst hij
        have : tstar j = s := hγinj j (htstar_I j) hsI hjeq
        linarith [hs.2]
      · exact Set.disjoint_left.mp (hγdisj j i hij) ⟨tstar j, htstar_I j, rfl⟩ ⟨s, hsI, hjeq.symm⟩
  have hdisj_UV : Disjoint U₀ V₀ := disjoint_sdiff_self_right
  have hcov_UV : S \ (F_sep : Set ℂ) ⊆ U₀ ∪ V₀ := by
    intro z hz
    by_cases hzU : z ∈ U₀
    · exact Or.inl hzU
    · exact Or.inr ⟨hz, hzU⟩
  have hA_sub : A ∩ (S \ (F_sep : Set ℂ)) ⊆ U₀ := by
    intro z ⟨hzA, hzS, hzF⟩
    by_cases hzΓ : z ∈ Γ
    · rcases Set.mem_iUnion.mp hzΓ with ⟨i, s, hsI, rfl⟩
      have hs0 : s = 0 := by
        by_contra hne0
        have hspos : 0 < s := lt_of_le_of_ne hsI.1 (Ne.symm hne0)
        rcases eq_or_lt_of_le hsI.2 with rfl | hslt1
        · exact Set.disjoint_left.mp hAB hzA (hγ1 i)
        · exact (hγint i s ⟨hspos, hslt1⟩).1 hzA
      subst hs0
      have htpos : 0 < tstar i := by
        refine lt_of_le_of_ne (htstar_I i).1 ?_
        intro h0eq
        apply hzF
        rw [Finset.mem_coe]
        exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, by rw [← h0eq]⟩
      refine Or.inr (Set.mem_iUnion.mpr ⟨i, 0, ⟨le_rfl, htpos⟩, rfl⟩)
    · have hzO : z ∈ O := ⟨hzS, hzΓ⟩
      have hWR : ReachComp O A γ (pathComp O z) :=
        ReachComp.base ⟨z, hzO, rfl⟩ ⟨z, mem_pathComp_self hzO, hzA⟩
      refine Or.inl ?_
      simp only [Set.mem_iUnion]
      exact ⟨pathComp O z, hWR, mem_pathComp_self hzO⟩
  have hB_sub : B ∩ (S \ (F_sep : Set ℂ)) ⊆ V₀ := by
    intro z ⟨hzB, hzSF⟩
    refine ⟨hzSF, fun hzU => ?_⟩
    rcases hzU with hzW | hzγ
    · simp only [Set.mem_iUnion] at hzW
      rcases hzW with ⟨W, hWR, hzW⟩
      exact Set.disjoint_left.mp (hnoB W hWR) hzW hzB
    · simp only [Set.mem_iUnion] at hzγ
      rcases hzγ with ⟨i, s, hs, rfl⟩
      have hslt1 : s < 1 := lt_of_lt_of_le hs.2 (htstar_I i).2
      rcases eq_or_lt_of_le hs.1 with rfl | hspos
      · exact Set.disjoint_left.mp hAB (hγ0 i) hzB
      · exact (hγint i s ⟨hspos, hslt1⟩).2 hzB
  -- Both `U₀` and `V₀` are relatively open in `S`, hence separated by balls
  have hU₀_open : ∀ p ∈ U₀, ∃ r : ℝ, 0 < r ∧ Disjoint (Metric.ball p r) V₀ := by
    intro p hp
    rcases hp with hpW | hpγ
    · simp only [Set.mem_iUnion] at hpW
      rcases hpW with ⟨W, hWR, hpW⟩
      rcases hWR.isPathComp with ⟨x, _, rfl⟩
      obtain ⟨δ, hδ, hδ_sub⟩ := peano_pathComp_relOpen hX hu hΓcl p hpW
      refine ⟨δ, hδ, Set.disjoint_left.mpr fun z hzball hzV => ?_⟩
      have hzW : z ∈ pathComp O x := hδ_sub ⟨hzV.1.1, hzball⟩
      have hzU : z ∈ U₀ := Or.inl (by
        simp only [Set.mem_iUnion]
        exact ⟨pathComp O x, hWR, hzW⟩)
      exact hzV.2 hzU
    · simp only [Set.mem_iUnion] at hpγ
      rcases hpγ with ⟨i, s, hs, rfl⟩
      have hsI : s ∈ I_unit := ⟨hs.1, hs.2.le.trans (htstar_I i).2⟩
      obtain ⟨δ₁, hδ₁, hδ₁_sub⟩ :=
        exists_ball_inter_Gamma_subset hγc hγinj hγdisj hsI isClosed_Ici (not_le.mpr hs.2)
      obtain ⟨N, δ₂, hδ₂, hNsub, hballN, hNpath⟩ := peano_local_path_nhds hX hu (hγS i hsI) hδ₁
      refine ⟨δ₂, hδ₂, Set.disjoint_left.mpr fun z hzball hzV => ?_⟩
      have hzN : z ∈ N := hballN ⟨hzV.1.1, hzball⟩
      have hzU : z ∈ U₀ := by
        by_cases hzΓ : z ∈ Γ
        · obtain ⟨s', hs'I, hs'not, rfl⟩ := hδ₁_sub z ⟨hzΓ, (hNsub hzN).2⟩
          exact Or.inr (Set.mem_iUnion.mpr ⟨i, s', ⟨hs'I.1, lt_of_not_ge hs'not⟩, rfl⟩)
        · have hzO : z ∈ O := ⟨hzV.1.1, hzΓ⟩
          obtain ⟨σ, hσc, hσN, hσ0, hσ1⟩ := (hNpath z hzN).symm
          have hσS : Set.MapsTo σ I_unit S := hσN.mono_right fun w hw => (hNsub hw).1
          obtain ⟨τ, _, _, hτ1Γ, hτsub, _, hτ1cl⟩ :=
            first_hit_closed hΓcl hσc hσS (hσ0 ▸ hzΓ) (hσ1 ▸ Set.mem_iUnion.mpr ⟨i, s, hsI, rfl⟩)
          have hτ1N : τ 1 ∈ N := by
            rcases hτsub ⟨1, one_mem_I_unit, rfl⟩ with ⟨r, hr, hreq⟩
            rw [← hreq]; exact hσN hr
          obtain ⟨s', hs'I, hs'not, hτ1eq⟩ := hδ₁_sub (τ 1) ⟨hτ1Γ, (hNsub hτ1N).2⟩
          have hs'_lt : s' < tstar i := lt_of_not_ge hs'not
          obtain ⟨b, hbT, hs'b⟩ := exists_lt_of_lt_csSup (hT_ne i) hs'_lt
          have hb_ne0 : b ≠ 0 := ne_of_gt (lt_of_le_of_lt hs'I.1 hs'b)
          rcases hbT with rfl | ⟨hbI, W, hWR, hWb⟩
          · exact (hb_ne0 rfl).elim
          · have hWzR : ReachComp O A γ (pathComp O z) :=
              ReachComp.step hWR ⟨z, hzO, rfl⟩ hs'I hbI hs'b hWb (by
                rw [← hσ0, ← hτ1eq]; exact hτ1cl)
            refine Or.inl ?_
            simp only [Set.mem_iUnion]
            exact ⟨pathComp O z, hWzR, mem_pathComp_self hzO⟩
      exact hzV.2 hzU
  have hV₀_open : ∀ p ∈ V₀, ∃ r : ℝ, 0 < r ∧ Disjoint (Metric.ball p r) U₀ := by
    intro p hp
    rcases hp with ⟨⟨hpS, hpF⟩, hpU⟩
    by_cases hpΓ : p ∈ Γ
    · rcases Set.mem_iUnion.mp hpΓ with ⟨i, s, hsI, rfl⟩
      have hts_le : tstar i ≤ s := by
        by_contra hlt
        exact hpU (Or.inr (Set.mem_iUnion.mpr ⟨i, s, ⟨hsI.1, lt_of_not_ge hlt⟩, rfl⟩))
      have hts_ne : tstar i ≠ s := by
        intro heq
        apply hpF
        rw [Finset.mem_coe]
        exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, by rw [heq]⟩
      have hts_lt : tstar i < s := lt_of_le_of_ne hts_le hts_ne
      obtain ⟨δ₁, hδ₁, hδ₁_sub⟩ :=
        exists_ball_inter_Gamma_subset hγc hγinj hγdisj hsI isClosed_Iic (not_le.mpr hts_lt)
      obtain ⟨N, δ₂, hδ₂, hNsub, hballN, hNpath⟩ := peano_local_path_nhds hX hu (hγS i hsI) hδ₁
      refine ⟨δ₂, hδ₂, Set.disjoint_left.mpr fun z hzball hzU => ?_⟩
      have hzS : z ∈ S := (hU₀_sub hzU).1
      have hzN : z ∈ N := hballN ⟨hzS, hzball⟩
      rcases hzU with hzW | hzγ
      · simp only [Set.mem_iUnion] at hzW
        rcases hzW with ⟨W, hWR, hzW⟩
        rcases hWR.isPathComp with ⟨xW, _, rfl⟩
        have hzO : z ∈ O := pathComp_subset hzW
        obtain ⟨σ, hσc, hσN, hσ0, hσ1⟩ := (hNpath z hzN).symm
        have hσS : Set.MapsTo σ I_unit S := hσN.mono_right fun w hw => (hNsub hw).1
        obtain ⟨τ, _, _, hτ1Γ, hτsub, _, hτ1cl⟩ :=
          first_hit_closed hΓcl hσc hσS (hσ0 ▸ hzO.2) (hσ1 ▸ Set.mem_iUnion.mpr ⟨i, s, hsI, rfl⟩)
        have hτ1N : τ 1 ∈ N := by
          rcases hτsub ⟨1, one_mem_I_unit, rfl⟩ with ⟨r, hr, hreq⟩
          rw [← hreq]; exact hσN hr
        obtain ⟨s', hs'I, hs'not, hτ1eq⟩ := hδ₁_sub (τ 1) ⟨hτ1Γ, (hNsub hτ1N).2⟩
        have hts' : tstar i < s' := lt_of_not_ge hs'not
        have hpeq : pathComp O (σ 0) = pathComp O xW := by
          rw [hσ0]; exact pathComp_eq_of_mem hzW
        have hs'T : s' ∈ Tset i := Or.inr ⟨hs'I, pathComp O xW, hWR, by
          rw [← hτ1eq, ← hpeq]; exact hτ1cl⟩
        exact not_lt_of_ge (le_csSup (hT_bdd i) hs'T) hts'
      · simp only [Set.mem_iUnion] at hzγ
        rcases hzγ with ⟨j, r, hr, rfl⟩
        have hrI : r ∈ I_unit := ⟨hr.1, hr.2.le.trans (htstar_I j).2⟩
        have hzΓ : γ j r ∈ Γ := Set.mem_iUnion.mpr ⟨j, r, hrI, rfl⟩
        obtain ⟨s', hs'I, hs'not, hjeq⟩ := hδ₁_sub (γ j r) ⟨hzΓ, (hNsub hzN).2⟩
        by_cases hji : j = i
        · subst hji
          have : r = s' := hγinj j hrI hs'I hjeq
          subst this
          exact hs'not hr.2.le
        · exact Set.disjoint_left.mp (hγdisj j i hji) ⟨r, hrI, rfl⟩ ⟨s', hs'I, hjeq.symm⟩
    · have hpO : p ∈ O := ⟨hpS, hpΓ⟩
      obtain ⟨δ, hδ, hδ_sub⟩ := peano_pathComp_relOpen hX hu hΓcl p (mem_pathComp_self hpO)
      refine ⟨δ, hδ, Set.disjoint_left.mpr fun z hzball hzU => ?_⟩
      have hzP : z ∈ pathComp O p := hδ_sub ⟨(hU₀_sub hzU).1, hzball⟩
      rcases hzU with hzW | hzγ
      · simp only [Set.mem_iUnion] at hzW
        rcases hzW with ⟨W, hWR, hzW⟩
        rcases hWR.isPathComp with ⟨xW, _, rfl⟩
        have hWeq : pathComp O p = pathComp O xW := by
          rw [← pathComp_eq_of_mem hzP, pathComp_eq_of_mem hzW]
        have hp_in_U : p ∈ U₀ := Or.inl (by
          simp only [Set.mem_iUnion]
          exact ⟨pathComp O xW, hWR, hWeq ▸ mem_pathComp_self hpO⟩)
        exact hpU hp_in_U
      · simp only [Set.mem_iUnion] at hzγ
        rcases hzγ with ⟨i, s, hs, rfl⟩
        have hzO : γ i s ∈ O := pathComp_subset hzP
        exact hzO.2 (Set.mem_iUnion.mpr ⟨i, s, ⟨hs.1, hs.2.le.trans (htstar_I i).2⟩, rfl⟩)
  obtain ⟨U, V, hU, hV, hUV, hU₀U, hV₀V⟩ := exists_disjoint_open_of_sep hU₀_open hV₀_open
  exact ⟨F_sep, hF_card, U, V, hU, hV, hUV,
    hcov_UV.trans (Set.union_subset_union hU₀U hV₀V),
    hA_sub.trans hU₀U, hB_sub.trans hV₀V⟩

/-- Explicit finite alternating trail of length `m` from `A` to `B`. -/
private structure AugTrail {n : ℕ} (O A B : Set ℂ) (γ : Fin n → ℝ → ℂ) (m : ℕ) where
  W : Fin (m + 1) → Set ℂ
  hW : ∀ k, IsPathComp O (W k)
  hA : (W 0 ∩ A).Nonempty
  hB : (W (Fin.last m) ∩ B).Nonempty
  idx : Fin m → Fin n
  a : Fin m → ℝ
  b : Fin m → ℝ
  ha : ∀ r, a r ∈ I_unit
  hb : ∀ r, b r ∈ I_unit
  hab : ∀ r, a r < b r
  hWb : ∀ r, γ (idx r) (b r) ∈ closure (W r.castSucc)
  hWa : ∀ r, γ (idx r) (a r) ∈ closure (W r.succ)

/-- Prefix of an alternating trail ending at a specific component `W_end`. -/
private structure PreTrail {n : ℕ} (O A : Set ℂ) (γ : Fin n → ℝ → ℂ) (m : ℕ) where
  W : Fin (m + 1) → Set ℂ
  hW : ∀ k, IsPathComp O (W k)
  hA : (W 0 ∩ A).Nonempty
  idx : Fin m → Fin n
  a : Fin m → ℝ
  b : Fin m → ℝ
  ha : ∀ r, a r ∈ I_unit
  hb : ∀ r, b r ∈ I_unit
  hab : ∀ r, a r < b r
  hWb : ∀ r, γ (idx r) (b r) ∈ closure (W r.castSucc)
  hWa : ∀ r, γ (idx r) (a r) ∈ closure (W r.succ)

private lemma exists_preTrail_of_reachComp {n : ℕ} {O A : Set ℂ} {γ : Fin n → ℝ → ℂ} {W : Set ℂ}
    (h : ReachComp O A γ W) :
    ∃ m : ℕ, ∃ tr : PreTrail O A γ m, tr.W (Fin.last m) = W := by
  induction h with
  | @base W₀ hW₀ hA₀ =>
    refine ⟨0, {
      W := fun _ => W₀
      hW := fun _ => hW₀
      hA := hA₀
      idx := Fin.elim0
      a := Fin.elim0
      b := Fin.elim0
      ha := fun r => Fin.elim0 r
      hb := fun r => Fin.elim0 r
      hab := fun r => Fin.elim0 r
      hWb := fun r => Fin.elim0 r
      hWa := fun r => Fin.elim0 r
    }, rfl⟩
  | @step W₀ W' _ hW' i a b ha hb hab hWb hW'a ih =>
    rcases ih with ⟨m, tr, hlast⟩
    refine ⟨m + 1, {
      W := fun k => if hk : k.1 < m + 1 then tr.W ⟨k.1, hk⟩ else W'
      hW := fun k => by
        split_ifs with hk
        · exact tr.hW ⟨k.1, hk⟩
        · exact hW'
      hA := by
        have h0 : (0 : Fin (m + 2)).1 < m + 1 := Nat.succ_pos m
        simpa [h0] using tr.hA
      idx := fun r => if hr : r.1 < m then tr.idx ⟨r.1, hr⟩ else i
      a := fun r => if hr : r.1 < m then tr.a ⟨r.1, hr⟩ else a
      b := fun r => if hr : r.1 < m then tr.b ⟨r.1, hr⟩ else b
      ha := fun r => by
        split_ifs with hr
        · exact tr.ha ⟨r.1, hr⟩
        · exact ha
      hb := fun r => by
        split_ifs with hr
        · exact tr.hb ⟨r.1, hr⟩
        · exact hb
      hab := fun r => by
        split_ifs with hr
        · exact tr.hab ⟨r.1, hr⟩
        · exact hab
      hWb := fun r => by
        by_cases hr : r.1 < m
        · have hr' : (r.castSucc).1 < m + 1 := by simp; omega
          simp only [hr, hr', ↓reduceDIte]
          exact tr.hWb ⟨r.1, hr⟩
        · have hrm : r.1 = m := by omega
          have hr' : (r.castSucc).1 < m + 1 := by simp [hrm]
          simp only [hr, hr', ↓reduceDIte]
          have hfin : (⟨(r.castSucc).1, hr'⟩ : Fin (m + 1)) = Fin.last m := by
            ext; simp [hrm]
          rw [hfin, hlast]
          exact hWb
      hWa := fun r => by
        by_cases hr : r.1 < m
        · have hr' : (r.succ).1 < m + 1 := by simp; omega
          simp only [hr, hr', ↓reduceDIte]
          exact tr.hWa ⟨r.1, hr⟩
        · have hrm : r.1 = m := by omega
          have hr' : ¬ (r.succ).1 < m + 1 := by simp [hrm]
          simp only [hr, hr', ↓reduceDIte]
          exact hW'a
    }, by simp⟩

/-- Shortest trail has pairwise distinct components. -/
private lemma min_augTrail_W_inj {n : ℕ} {O A B : Set ℂ} {γ : Fin n → ℝ → ℂ} {m : ℕ}
    (tr : AugTrail O A B γ m)
    (hmin : ∀ m' < m, ¬ Nonempty (AugTrail O A B γ m')) :
    Function.Injective tr.W := by
  have hno_lt : ∀ k₁ k₂ : Fin (m + 1), k₁ < k₂ → tr.W k₁ = tr.W k₂ → False := by
    intro k₁ k₂ hlt heq
    set d : ℕ := k₂.1 - k₁.1
    have hd_pos : 0 < d := Nat.sub_pos_of_lt hlt
    have hd_le : d ≤ m := by omega
    set m' : ℕ := m - d
    have hm'_lt : m' < m := by omega
    let mapW : Fin (m' + 1) → Fin (m + 1) := fun j =>
      if hj : j.1 ≤ k₁.1 then ⟨j.1, by omega⟩ else ⟨j.1 + d, by omega⟩
    let mapR : Fin m' → Fin m := fun r =>
      if hr : r.1 < k₁.1 then ⟨r.1, by omega⟩ else ⟨r.1 + d, by omega⟩
    refine hmin m' hm'_lt ⟨{
      W := fun j => tr.W (mapW j)
      hW := fun j => tr.hW (mapW j)
      hA := by
        have h0 : mapW 0 = 0 := by ext; simp [mapW]
        rw [h0]; exact tr.hA
      hB := by
        by_cases hk2m : k₂.1 = m
        · have hm'eq : m' = k₁.1 := by omega
          have hlast : mapW (Fin.last m') = k₁ := by
            ext; dsimp only [mapW]; simp only [Fin.val_last, hm'eq, le_refl, ↓reduceDIte]
          have hk2_last : k₂ = Fin.last m := by ext; exact hk2m
          rw [hlast, heq, hk2_last]
          exact tr.hB
        · have hlast : mapW (Fin.last m') = Fin.last m := by
            ext; dsimp only [mapW]; simp only [Fin.val_last]; split_ifs <;> simp <;> omega
          rw [hlast]
          exact tr.hB
      idx := fun r => tr.idx (mapR r)
      a := fun r => tr.a (mapR r)
      b := fun r => tr.b (mapR r)
      ha := fun r => tr.ha (mapR r)
      hb := fun r => tr.hb (mapR r)
      hab := fun r => tr.hab (mapR r)
      hWb := fun r => by
        by_cases hr : r.1 < k₁.1
        · have h1 : mapW r.castSucc = (mapR r).castSucc := by
            ext; dsimp only [mapW, mapR]; simp only [Fin.val_castSucc]; split_ifs <;> simp; omega
          rw [h1]; exact tr.hWb (mapR r)
        · by_cases hreq : r.1 = k₁.1
          · have h1 : mapW r.castSucc = k₁ := by
              ext; dsimp only [mapW]; simp only [Fin.val_castSucc, hreq]; split_ifs <;> simp; omega
            have h2 : (mapR r).castSucc = k₂ := by
              ext; dsimp only [mapR]; simp only [Fin.val_castSucc, hreq]; split_ifs <;> simp <;> omega
            rw [h1, heq, ← h2]
            exact tr.hWb (mapR r)
          · have h1 : mapW r.castSucc = (mapR r).castSucc := by
              ext; dsimp only [mapW, mapR]; simp only [Fin.val_castSucc]; split_ifs <;> simp; omega
            rw [h1]; exact tr.hWb (mapR r)
      hWa := fun r => by
        by_cases hr : r.1 < k₁.1
        · have h1 : mapW r.succ = (mapR r).succ := by
            ext; dsimp only [mapW, mapR]; simp only [Fin.val_succ]; split_ifs <;> simp; omega
          rw [h1]; exact tr.hWa (mapR r)
        · have h1 : mapW r.succ = (mapR r).succ := by
            ext; dsimp only [mapW, mapR]; simp only [Fin.val_succ]; split_ifs <;> simp <;> omega
          rw [h1]; exact tr.hWa (mapR r)
    }⟩
  intro k₁ k₂ heq
  rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
  · exact (hno_lt k₁ k₂ hlt heq).elim
  · rfl
  · exact (hno_lt k₂ k₁ hgt heq.symm).elim

/-- Shortest trail forbids any backward jump from `W r₁.castSucc` to `W r₂.succ` (`r₁ < r₂`). -/
private lemma min_augTrail_no_back_jump {n : ℕ} {O A B : Set ℂ} {γ : Fin n → ℝ → ℂ} {m : ℕ}
    (tr : AugTrail O A B γ m)
    (hmin : ∀ m' < m, ¬ Nonempty (AugTrail O A B γ m'))
    {r₁ r₂ : Fin m} (hr : r₁ < r₂) {i : Fin n} {a' b' : ℝ}
    (ha' : a' ∈ I_unit) (hb' : b' ∈ I_unit)
    (hWb' : γ i b' ∈ closure (tr.W r₁.castSucc))
    (hWa' : γ i a' ∈ closure (tr.W r₂.succ)) :
    b' ≤ a' := by
  by_contra hlt
  have ha'b' : a' < b' := lt_of_not_ge hlt
  set d : ℕ := r₂.1 - r₁.1
  have hd_pos : 0 < d := Nat.sub_pos_of_lt hr
  set m' : ℕ := m - d
  have hm'_lt : m' < m := by omega
  have hr1_lt_m' : r₁.1 < m' := by omega
  let mapW : Fin (m' + 1) → Fin (m + 1) := fun j =>
    if hj : j.1 ≤ r₁.1 then ⟨j.1, by omega⟩ else ⟨j.1 + d, by omega⟩
  refine hmin m' hm'_lt ⟨{
    W := fun j => tr.W (mapW j)
    hW := fun j => tr.hW (mapW j)
    hA := by
      have h0 : mapW 0 = 0 := by ext; simp [mapW]
      rw [h0]; exact tr.hA
    hB := by
      have hlast : mapW (Fin.last m') = Fin.last m := by
        ext; dsimp only [mapW]; simp only [Fin.val_last]; split_ifs <;> simp <;> omega
      rw [hlast]; exact tr.hB
    idx := fun r =>
      if hr1 : r.1 < r₁.1 then tr.idx ⟨r.1, by omega⟩
      else if hr2 : r.1 = r₁.1 then i
      else tr.idx ⟨r.1 + d, by omega⟩
    a := fun r =>
      if hr1 : r.1 < r₁.1 then tr.a ⟨r.1, by omega⟩
      else if hr2 : r.1 = r₁.1 then a'
      else tr.a ⟨r.1 + d, by omega⟩
    b := fun r =>
      if hr1 : r.1 < r₁.1 then tr.b ⟨r.1, by omega⟩
      else if hr2 : r.1 = r₁.1 then b'
      else tr.b ⟨r.1 + d, by omega⟩
    ha := fun r => by
      split_ifs with hr1 hr2
      · exact tr.ha ⟨r.1, by omega⟩
      · exact ha'
      · exact tr.ha ⟨r.1 + d, by omega⟩
    hb := fun r => by
      split_ifs with hr1 hr2
      · exact tr.hb ⟨r.1, by omega⟩
      · exact hb'
      · exact tr.hb ⟨r.1 + d, by omega⟩
    hab := fun r => by
      split_ifs with hr1 hr2
      · exact tr.hab ⟨r.1, by omega⟩
      · exact ha'b'
      · exact tr.hab ⟨r.1 + d, by omega⟩
    hWb := fun r => by
      split_ifs with hr1 hr2
      · have h1 : mapW r.castSucc = (⟨r.1, by omega⟩ : Fin m).castSucc := by
          ext; dsimp only [mapW]; simp only [Fin.val_castSucc]; split_ifs <;> simp; omega
        rw [h1]; exact tr.hWb ⟨r.1, by omega⟩
      · have h1 : mapW r.castSucc = r₁.castSucc := by
          ext; dsimp only [mapW]; simp only [Fin.val_castSucc, hr2]; split_ifs <;> simp; omega
        rw [h1]; exact hWb'
      · have h1 : mapW r.castSucc = (⟨r.1 + d, by omega⟩ : Fin m).castSucc := by
          ext; dsimp only [mapW]; simp only [Fin.val_castSucc]; split_ifs <;> simp; omega
        rw [h1]; exact tr.hWb ⟨r.1 + d, by omega⟩
    hWa := fun r => by
      split_ifs with hr1 hr2
      · have h1 : mapW r.succ = (⟨r.1, by omega⟩ : Fin m).succ := by
          ext; dsimp only [mapW]; simp only [Fin.val_succ]; split_ifs <;> simp; omega
        rw [h1]; exact tr.hWa ⟨r.1, by omega⟩
      · have h1 : mapW r.succ = r₂.succ := by
          ext; dsimp only [mapW]; simp only [Fin.val_succ, hr2]; split_ifs <;> simp <;> omega
        rw [h1]; exact hWa'
      · have h1 : mapW r.succ = (⟨r.1 + d, by omega⟩ : Fin m).succ := by
          ext; dsimp only [mapW]; simp only [Fin.val_succ]; split_ifs <;> simp <;> omega
        rw [h1]; exact tr.hWa ⟨r.1 + d, by omega⟩
  }⟩

/-- Walk a strictly rank-increasing option-valued map `next : Piece → Option Piece` to a terminal
    piece, collecting the continuous concatenated path. -/
private def walkList {α : Type*} (next : α → Option α) (fuel : ℕ) (p : α) : List α :=
  match fuel with
  | 0 => [p]
  | fuel' + 1 =>
    match next p with
    | none => [p]
    | some q => p :: walkList next fuel' q

private lemma mem_walkList_self {α : Type*} (next : α → Option α) (fuel : ℕ) (p : α) :
    p ∈ walkList next fuel p := by
  cases fuel with
  | zero => simp [walkList]
  | succ fuel' =>
    unfold walkList
    cases next p <;> simp

private lemma walkList_closed_next {α : Type*} (next : α → Option α) (rank : α → ℕ) (bound : ℕ)
    (hrank : ∀ p q, next p = some q → rank p < rank q)
    (hbdd : ∀ p, rank p ≤ bound)
    {s p q : α} (hp : p ∈ walkList next bound s) (hnext : next p = some q) :
    q ∈ walkList next bound s := by
  suffices h : ∀ (fuel : ℕ) (x : α), bound - rank x ≤ fuel →
      p ∈ walkList next fuel x → q ∈ walkList next fuel x by
    exact h bound s (Nat.sub_le bound (rank s)) hp
  intro fuel
  induction fuel with
  | zero =>
    intro x hfx hpx
    simp only [walkList, List.mem_singleton] at hpx
    subst hpx
    have := hrank p q hnext
    have := hbdd q
    omega
  | succ f ih =>
    intro x hfx hpx
    unfold walkList at hpx ⊢
    cases hnx : next x with
    | none =>
      rw [hnx] at hpx
      simp only [List.mem_singleton] at hpx
      subst hpx
      rw [hnext] at hnx
      cases hnx
    | some y =>
      rw [hnx] at hpx
      rcases List.mem_cons.mp hpx with rfl | hpy
      · rw [hnext] at hnx
        cases hnx
        exact List.mem_cons_of_mem p (mem_walkList_self next f q)
      · have hyf : bound - rank y ≤ f := by
          have := hrank x y hnx
          have := hbdd y
          omega
        exact List.mem_cons_of_mem x (ih y hyf hpy)

private lemma walkList_disjoint_of_sources {α : Type*} (next : α → Option α)
    (hnext_inj : ∀ p₁ p₂ q, next p₁ = some q → next p₂ = some q → p₁ = p₂)
    {s₁ s₂ : α} (hs₁ : ∀ p, next p ≠ some s₁) (hs₂ : ∀ p, next p ≠ some s₂) (hne : s₁ ≠ s₂)
    (fuel : ℕ) :
    ∀ x, x ∈ walkList next fuel s₁ → x ∉ walkList next fuel s₂ := by
  intro x hx₁ hx₂
  apply hne
  have hiter : ∀ (f : ℕ) (u z : α), z ∈ walkList next f u →
      ∃ k : ℕ, k ≤ f ∧ Nat.iterate (fun o => o.bind next) k (some u) = some z := by
    intro f
    induction f with
    | zero =>
      intro u z hz
      simp only [walkList, List.mem_singleton] at hz
      exact ⟨0, le_rfl, by simp [hz]⟩
    | succ f' ihf =>
      intro u z hz
      unfold walkList at hz
      cases hnu : next u with
      | none =>
        rw [hnu] at hz
        simp only [List.mem_singleton] at hz
        exact ⟨0, Nat.zero_le _, by simp [hz]⟩
      | some v =>
        rw [hnu] at hz
        rcases List.mem_cons.mp hz with rfl | hzv
        · exact ⟨0, Nat.zero_le _, by simp⟩
        · rcases ihf v z hzv with ⟨k, hkf, hk⟩
          refine ⟨k + 1, Nat.succ_le_succ hkf, ?_⟩
          rw [Function.iterate_succ_apply]
          simpa [Option.bind, hnu] using hk
  rcases hiter fuel s₁ x hx₁ with ⟨k₁, _, hk₁⟩
  rcases hiter fuel s₂ x hx₂ with ⟨k₂, _, hk₂⟩
  have hmain : ∀ (s : ℕ) (j₁ j₂ : ℕ), j₁ + j₂ ≤ s →
      ∀ z, Nat.iterate (fun o => o.bind next) j₁ (some s₁) = some z →
        Nat.iterate (fun o => o.bind next) j₂ (some s₂) = some z → s₁ = s₂ := by
    intro s
    induction s with
    | zero =>
      intro j₁ j₂ hj z hz₁ hz₂
      have hj₁ : j₁ = 0 := by omega
      have hj₂ : j₂ = 0 := by omega
      subst hj₁; subst hj₂
      simp only [Function.iterate_zero_apply, Option.some.injEq] at hz₁ hz₂
      exact hz₁.trans hz₂.symm
    | succ s' ihs =>
      intro j₁ j₂ hj z hz₁ hz₂
      cases j₁ with
      | zero =>
        cases j₂ with
        | zero =>
          simp only [Function.iterate_zero_apply, Option.some.injEq] at hz₁ hz₂
          exact hz₁.trans hz₂.symm
        | succ j₂' =>
          simp only [Function.iterate_zero_apply, Option.some.injEq] at hz₁
          subst hz₁
          rw [Function.iterate_succ_apply'] at hz₂
          cases hprev : Nat.iterate (fun o => o.bind next) j₂' (some s₂) with
          | none => rw [hprev] at hz₂; simp at hz₂
          | some w =>
            rw [hprev] at hz₂
            exact (hs₁ w hz₂).elim
      | succ j₁' =>
        cases j₂ with
        | zero =>
          simp only [Function.iterate_zero_apply, Option.some.injEq] at hz₂
          subst hz₂
          rw [Function.iterate_succ_apply'] at hz₁
          cases hprev : Nat.iterate (fun o => o.bind next) j₁' (some s₁) with
          | none => rw [hprev] at hz₁; simp at hz₁
          | some w =>
            rw [hprev] at hz₁
            exact (hs₂ w hz₁).elim
        | succ j₂' =>
          rw [Function.iterate_succ_apply'] at hz₁ hz₂
          cases h1 : Nat.iterate (fun o => o.bind next) j₁' (some s₁) with
          | none => rw [h1] at hz₁; simp at hz₁
          | some w₁ =>
            cases h2 : Nat.iterate (fun o => o.bind next) j₂' (some s₂) with
            | none => rw [h2] at hz₂; simp at hz₂
            | some w₂ =>
              rw [h1] at hz₁; rw [h2] at hz₂
              have hw : w₁ = w₂ := hnext_inj w₁ w₂ z hz₁ hz₂
              subst hw
              exact ihs j₁' j₂' (by omega) w₁ h1 h2
  exact hmain (k₁ + k₂) k₁ k₂ le_rfl x hk₁ hk₂

/-- Concatenate paths along `walkList next fuel p`. -/
private lemma walkList_concat_path {α : Type*} (next : α → Option α) (rank : α → ℕ) (bound : ℕ)
    (hrank : ∀ p q, next p = some q → rank p < rank q)
    (hbdd : ∀ p, rank p ≤ bound)
    (pathOf : α → ℝ → ℂ)
    (hcont : ∀ p, ContinuousOn (pathOf p) I_unit)
    (hjoin : ∀ p q, next p = some q → pathOf p 1 = pathOf q 0)
    {B : Set ℂ} (hB : ∀ p, next p = none → pathOf p 1 ∈ B)
    (p : α) :
    ∃ η : ℝ → ℂ, ContinuousOn η I_unit ∧ η 0 = pathOf p 0 ∧ η 1 ∈ B ∧
      η '' I_unit ⊆ ⋃ q ∈ walkList next bound p, pathOf q '' I_unit := by
  suffices h : ∀ (fuel : ℕ) (x : α), bound - rank x ≤ fuel →
      ∃ η : ℝ → ℂ, ContinuousOn η I_unit ∧ η 0 = pathOf x 0 ∧ η 1 ∈ B ∧
        η '' I_unit ⊆ ⋃ q ∈ walkList next fuel x, pathOf q '' I_unit by
    exact h bound p (Nat.sub_le bound (rank p))
  intro fuel
  induction fuel with
  | zero =>
    intro x hfx
    have hnone : next x = none := by
      cases hnx : next x with
      | none => rfl
      | some y =>
        have := hrank x y hnx
        have := hbdd y
        omega
    refine ⟨pathOf x, hcont x, rfl, hB x hnone, ?_⟩
    intro z hz
    simp only [walkList, List.mem_singleton, Set.mem_iUnion]
    exact ⟨x, rfl, hz⟩
  | succ f ih =>
    intro x hfx
    cases hnx : next x with
    | none =>
      refine ⟨pathOf x, hcont x, rfl, hB x hnx, ?_⟩
      intro z hz
      simp only [walkList, hnx, List.mem_singleton, Set.mem_iUnion]
      exact ⟨x, rfl, hz⟩
    | some y =>
      have hyf : bound - rank y ≤ f := by
        have := hrank x y hnx
        have := hbdd y
        omega
      rcases ih y hyf with ⟨ηy, hηyc, hηy0, hηy1, hηyimg⟩
      refine ⟨pathConcat (pathOf x) ηy,
        pathConcat_continuousOn (hcont x) hηyc ((hjoin x y hnx).trans hηy0.symm),
        pathConcat_zero _ _, by rw [pathConcat_one]; exact hηy1, ?_⟩
      intro z hz
      have hsub := pathConcat_image_subset (pathOf x) ηy hz
      simp only [walkList, hnx, List.mem_cons, Set.mem_iUnion]
      rcases hsub with hzx | hzy
      · exact ⟨x, Or.inl rfl, hzx⟩
      · rcases Set.mem_iUnion.mp (hηyimg hzy) with ⟨q, hq⟩
        rcases Set.mem_iUnion.mp hq with ⟨hqmem, hzq⟩
        exact ⟨q, Or.inr hqmem, hzq⟩

/-- Subcase 2 of Menger inductive step: an alternating trail from `A` to `B` augments `n` disjoint
    arcs to `n + 1` pairwise disjoint injective arcs from `A` to `B`. -/
private lemma arc_succ_of_reachComp_inter_B
    {X_c : ℝ → ℂ} (hX : Continuous X_c) {u : ℝ} (hu : 0 ≤ u)
    {A B : Set ℂ} (hAB : Disjoint A B)
    {n : ℕ} {γ : Fin n → ℝ → ℂ}
    (hγc : ∀ i, ContinuousOn (γ i) I_unit)
    (hγinj : ∀ i, Set.InjOn (γ i) I_unit)
    (hγS : ∀ i, Set.MapsTo (γ i) I_unit (X_c '' Set.Icc (0 : ℝ) u))
    (hγ0 : ∀ i, γ i 0 ∈ A)
    (hγ1 : ∀ i, γ i 1 ∈ B)
    (hγdisj : ∀ i j, i ≠ j → Disjoint (γ i '' I_unit) (γ j '' I_unit))
    {W_end : Set ℂ}
    (hWR : ReachComp ((X_c '' Set.Icc (0 : ℝ) u) \ (⋃ j : Fin n, γ j '' I_unit)) A γ W_end)
    (hWB : (W_end ∩ B).Nonempty) :
    arc (X_c '' Set.Icc (0 : ℝ) u) A B (n + 1) := by
  set S := X_c '' Set.Icc (0 : ℝ) u
  set Γ := ⋃ j : Fin n, γ j '' I_unit
  set O := S \ Γ
  have hex_trail : ∃ m : ℕ, Nonempty (AugTrail O A B γ m) := by
    rcases exists_preTrail_of_reachComp hWR with ⟨m, pt, hlast⟩
    exact ⟨m, ⟨{
      W := pt.W
      hW := pt.hW
      hA := pt.hA
      hB := hlast.symm ▸ hWB
      idx := pt.idx
      a := pt.a
      b := pt.b
      ha := pt.ha
      hb := pt.hb
      hab := pt.hab
      hWb := pt.hWb
      hWa := pt.hWa
    }⟩⟩
  set m : ℕ := Nat.find hex_trail
  have htr_nonempty : Nonempty (AugTrail O A B γ m) := Nat.find_spec hex_trail
  have hmin : ∀ m' < m, ¬ Nonempty (AugTrail O A B γ m') := fun m' hm' => Nat.find_min hex_trail hm'
  let tr : AugTrail O A B γ m := Classical.choice htr_nonempty
  have hW_inj : Function.Injective tr.W := min_augTrail_W_inj tr hmin
  have hW_disj : ∀ k₁ k₂ : Fin (m + 1), k₁ ≠ k₂ → Disjoint (tr.W k₁) (tr.W k₂) := by
    intro k₁ k₂ hne
    rcases (tr.hW k₁).eq_or_disjoint (tr.hW k₂) with heq | hdisj
    · exact (hne (hW_inj heq)).elim
    · exact hdisj
  have hW_sub_O : ∀ k : Fin (m + 1), tr.W k ⊆ O := by
    intro k
    rcases tr.hW k with ⟨_, _, hEq⟩
    rw [hEq]; exact pathComp_subset
  -- Perturb each `tr.a r` and `tr.b r` to locally accessible bridge endpoints `a' r`, `b' r`
  have hex_beta : ∀ r : Fin m, ∃ b' ∈ I_unit, |b' - tr.b r| < (tr.b r - tr.a r) / 3 ∧
      ∃ β : ℝ → ℂ, ContinuousOn β I_unit ∧ β 0 ∈ tr.W r.castSucc ∧
        β 1 = γ (tr.idx r) b' ∧ ∀ s ∈ Set.Ico (0 : ℝ) 1, β s ∈ tr.W r.castSucc := fun r =>
    local_access_Gamma hX hu hγc hγinj hγS hγdisj (tr.hW r.castSucc) (tr.hb r) (tr.hWb r)
      (by linarith [tr.hab r])
  have hex_alpha : ∀ r : Fin m, ∃ a' ∈ I_unit, |a' - tr.a r| < (tr.b r - tr.a r) / 3 ∧
      ∃ αraw : ℝ → ℂ, ContinuousOn αraw I_unit ∧ αraw 0 ∈ tr.W r.succ ∧
        αraw 1 = γ (tr.idx r) a' ∧ ∀ s ∈ Set.Ico (0 : ℝ) 1, αraw s ∈ tr.W r.succ := fun r =>
    local_access_Gamma hX hu hγc hγinj hγS hγdisj (tr.hW r.succ) (tr.ha r) (tr.hWa r)
      (by linarith [tr.hab r])
  choose b' hb'I hb'dist β hβc hβ0 hβ1 hβIco using hex_beta
  choose a' ha'I ha'dist αraw hαrawc hαraw0 hαraw1 hαrawIco using hex_alpha
  let α : Fin m → ℝ → ℂ := fun r => pathRev (αraw r)
  have hαc : ∀ r, ContinuousOn (α r) I_unit := fun r => pathRev_continuousOn (hαrawc r)
  have hα0 : ∀ r, α r 0 = γ (tr.idx r) (a' r) := fun r => by simp [α, pathRev, hαraw1 r]
  have hα1 : ∀ r, α r 1 ∈ tr.W r.succ := fun r => by simp [α, pathRev, hαraw0 r]
  have hαIoc : ∀ r, ∀ s ∈ Set.Ioc (0 : ℝ) 1, α r s ∈ tr.W r.succ := fun r s hs =>
    hαrawIco r (1 - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have ha'b' : ∀ r : Fin m, a' r < b' r := by
    intro r
    have h1 := (abs_lt.mp (ha'dist r)).2
    have h2 := (abs_lt.mp (hb'dist r)).1
    linarith [tr.hab r]
  have hb'_cl : ∀ r : Fin m, γ (tr.idx r) (b' r) ∈ closure (tr.W r.castSucc) := fun r =>
    hβ1 r ▸ mem_closure_of_path_Ico (hβc r) (hβIco r)
  have ha'_cl : ∀ r : Fin m, γ (tr.idx r) (a' r) ∈ closure (tr.W r.succ) := fun r =>
    hα0 r ▸ mem_closure_of_path_Ioc (hαc r) (hαIoc r)
  have hb'a'_le : ∀ r₁ r₂ : Fin m, r₁ < r₂ → tr.idx r₁ = tr.idx r₂ → b' r₁ ≤ a' r₂ := by
    intro r₁ r₂ hr hidx
    exact min_augTrail_no_back_jump tr hmin hr (ha'I r₂) (hb'I r₁)
      (hb'_cl r₁) (hidx ▸ ha'_cl r₂)
  have ha'_strict : ∀ r₁ r₂ : Fin m, r₁ < r₂ → tr.idx r₁ = tr.idx r₂ → a' r₁ < a' r₂ :=
    fun r₁ r₂ hr hidx => lt_of_lt_of_le (ha'b' r₁) (hb'a'_le r₁ r₂ hr hidx)
  have hb'_strict : ∀ r₁ r₂ : Fin m, r₁ < r₂ → tr.idx r₁ = tr.idx r₂ → b' r₁ < b' r₂ :=
    fun r₁ r₂ hr hidx => lt_of_le_of_lt (hb'a'_le r₁ r₂ hr hidx) (ha'b' r₂)
  -- Build one continuous bridge `br k` inside `tr.W k` for each `k : Fin (m + 1)`
  have hex_br : ∀ k : Fin (m + 1), ∃ f : ℝ → ℂ, ContinuousOn f I_unit ∧
      (∀ (hk0 : k.1 = 0), f 0 ∈ A) ∧
      (∀ (hk0 : 0 < k.1), f 0 = γ (tr.idx ⟨k.1 - 1, by omega⟩) (a' ⟨k.1 - 1, by omega⟩)) ∧
      (∀ (hkm : k.1 = m), f 1 ∈ B) ∧
      (∀ (hkm : k.1 < m), f 1 = γ (tr.idx ⟨k.1, hkm⟩) (b' ⟨k.1, hkm⟩)) ∧
      (∀ z ∈ f '' I_unit, z ∈ tr.W k ∨ (0 < k.1 ∧ z = f 0) ∨ (k.1 < m ∧ z = f 1)) := by
    intro k
    by_cases hk0 : k.1 = 0
    · have hk0_fin : k = 0 := Fin.ext hk0
      rcases tr.hA with ⟨xA, hxAW, hxAA⟩
      have hxAW' : xA ∈ tr.W k := hk0_fin ▸ hxAW
      by_cases hkm : k.1 = m
      · have hkm_fin : k = Fin.last m := Fin.ext hkm
        rcases tr.hB with ⟨xB, hxBW, hxBB⟩
        have hxBW' : xB ∈ tr.W k := hkm_fin ▸ hxBW
        obtain ⟨p, hpc, hpW, hp0, hp1⟩ := (tr.hW k).pathIn hxAW' hxBW'
        refine ⟨p, hpc, fun _ => hp0 ▸ hxAA, fun h => by omega, fun _ => hp1 ▸ hxBB,
          fun h => by omega, fun z ⟨t, ht, htz⟩ => Or.inl (htz ▸ hpW ht)⟩
      · have hkm_lt : k.1 < m := by omega
        set r0 : Fin m := ⟨k.1, hkm_lt⟩
        have hrc : r0.castSucc = k := Fin.ext rfl
        have hβ0W : β r0 0 ∈ tr.W k := hrc ▸ hβ0 r0
        obtain ⟨p, hpc, hpW, hp0, hp1⟩ := (tr.hW k).pathIn hxAW' hβ0W
        refine ⟨pathConcat p (β r0), pathConcat_continuousOn hpc (hβc r0) hp1,
          fun _ => by rw [pathConcat_zero, hp0]; exact hxAA,
          fun h => by omega,
          fun h => (hkm h).elim,
          fun h => by rw [pathConcat_one]; exact hβ1 r0,
          fun z hz => ?_⟩
        rcases pathConcat_image_subset p (β r0) hz with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
        · exact Or.inl (hpW ht)
        · rcases eq_or_lt_of_le ht.2 with rfl | hlt
          · exact Or.inr (Or.inr ⟨hkm_lt, by rw [pathConcat_one]⟩)
          · exact Or.inl (hrc ▸ hβIco r0 t ⟨ht.1, hlt⟩)
    · have hk0_pos : 0 < k.1 := Nat.pos_of_ne_zero hk0
      set rprev : Fin m := ⟨k.1 - 1, by omega⟩
      have hrs : rprev.succ = k := Fin.ext (by simp [rprev]; omega)
      have hα1W : α rprev 1 ∈ tr.W k := hrs ▸ hα1 rprev
      by_cases hkm : k.1 = m
      · have hkm_fin : k = Fin.last m := Fin.ext hkm
        rcases tr.hB with ⟨xB, hxBW, hxBB⟩
        have hxBW' : xB ∈ tr.W k := hkm_fin ▸ hxBW
        obtain ⟨p, hpc, hpW, hp0, hp1⟩ := (tr.hW k).pathIn hα1W hxBW'
        refine ⟨pathConcat (α rprev) p, pathConcat_continuousOn (hαc rprev) hpc hp0.symm,
          fun h => (hk0 h).elim,
          fun _ => by rw [pathConcat_zero]; exact hα0 rprev,
          fun _ => by rw [pathConcat_one, hp1]; exact hxBB,
          fun h => by omega,
          fun z hz => ?_⟩
        rcases pathConcat_image_subset (α rprev) p hz with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
        · rcases eq_or_lt_of_le ht.1 with h0 | hpos
          · exact Or.inr (Or.inl ⟨hk0_pos, by rw [pathConcat_zero, h0]⟩)
          · exact Or.inl (hrs ▸ hαIoc rprev t ⟨hpos, ht.2⟩)
        · exact Or.inl (hpW ht)
      · have hkm_lt : k.1 < m := by omega
        set rcur : Fin m := ⟨k.1, hkm_lt⟩
        have hrc : rcur.castSucc = k := Fin.ext rfl
        have hβ0W : β rcur 0 ∈ tr.W k := hrc ▸ hβ0 rcur
        obtain ⟨p, hpc, hpW, hp0, hp1⟩ := (tr.hW k).pathIn hα1W hβ0W
        let q := pathConcat (α rprev) (pathConcat p (β rcur))
        have hqc : ContinuousOn q I_unit :=
          pathConcat_continuousOn (hαc rprev)
            (pathConcat_continuousOn hpc (hβc rcur) hp1)
            (by rw [pathConcat_zero, hp0])
        refine ⟨q, hqc,
          fun h => (hk0 h).elim,
          fun _ => by dsimp only [q]; rw [pathConcat_zero]; exact hα0 rprev,
          fun h => (hkm h).elim,
          fun _ => by dsimp only [q]; rw [pathConcat_one, pathConcat_one]; exact hβ1 rcur,
          fun z hz => ?_⟩
        rcases pathConcat_image_subset (α rprev) (pathConcat p (β rcur)) hz with
          ⟨t, ht, rfl⟩ | hz2
        · rcases eq_or_lt_of_le ht.1 with h0 | hpos
          · exact Or.inr (Or.inl ⟨hk0_pos, by dsimp only [q]; rw [pathConcat_zero, ← h0]⟩)
          · exact Or.inl (hrs ▸ hαIoc rprev t ⟨hpos, ht.2⟩)
        · rcases pathConcat_image_subset p (β rcur) hz2 with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
          · exact Or.inl (hpW ht)
          · rcases eq_or_lt_of_le ht.2 with rfl | hlt
            · exact Or.inr (Or.inr ⟨hkm_lt, by dsimp only [q]; rw [pathConcat_one, pathConcat_one]⟩)
            · exact Or.inl (hrc ▸ hβIco rcur t ⟨ht.1, hlt⟩)
  choose br hbr_c hbr_0A hbr_0γ hbr_1B hbr_1γ hbr_img using hex_br
  -- Flat piece type `Piece = Fin (m + 1) ⊕ Fin n ⊕ Fin m`
  let Piece := Fin (m + 1) ⊕ Fin n ⊕ Fin m
  let mkBr : Fin (m + 1) → Piece := Sum.inl
  let mkInit : Fin n → Piece := fun i => Sum.inr (Sum.inl i)
  let mkAfter : Fin m → Piece := fun r => Sum.inr (Sum.inr r)
  let Rset (i : Fin n) : Finset (Fin m) := Finset.univ.filter (fun r => tr.idx r = i)
  let Rgt (r : Fin m) : Finset (Fin m) :=
    Finset.univ.filter (fun r' => tr.idx r' = tr.idx r ∧ r < r')
  let next : Piece → Option Piece := fun p =>
    match p with
    | Sum.inl k => if hk : k.1 < m then some (mkAfter ⟨k.1, hk⟩) else none
    | Sum.inr (Sum.inl i) =>
      if hne : (Rset i).Nonempty then some (mkBr ((Rset i).min' hne).succ) else none
    | Sum.inr (Sum.inr r) =>
      if hne : (Rgt r).Nonempty then some (mkBr ((Rgt r).min' hne).succ) else none
  let rank : Piece → ℕ := fun p =>
    match p with
    | Sum.inl k => 2 * k.1 + 1
    | Sum.inr (Sum.inl _) => 0
    | Sum.inr (Sum.inr r) => 2 * r.1 + 2
  set bound : ℕ := 2 * m + 2
  have hbdd : ∀ p : Piece, rank p ≤ bound := by
    rintro (k | i | r) <;> dsimp [rank, bound] <;> omega
  have hrank : ∀ p q : Piece, next p = some q → rank p < rank q := by
    intro p q hnq
    cases p with
    | inl k =>
      dsimp only [next] at hnq
      split_ifs at hnq with hk
      · cases hnq; dsimp [rank, mkAfter]; omega
    | inr p' =>
      cases p' with
      | inl i =>
        dsimp only [next] at hnq
        split_ifs at hnq with hne
        · cases hnq; dsimp [rank, mkBr]; omega
      | inr r =>
        dsimp only [next] at hnq
        split_ifs at hnq with hne
        · cases hnq
          have hmem := (Rgt r).min'_mem hne
          simp only [Rgt, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
          dsimp [rank, mkBr]
          have : r.1 < ((Rgt r).min' hne).1 := hmem.2
          omega
  have hnext_inj : ∀ p₁ p₂ q : Piece, next p₁ = some q → next p₂ = some q → p₁ = p₂ := by
    intro p₁ p₂ q h1 h2
    cases q with
    | inl k =>
      -- `p₁` and `p₂` must be `mkInit` or `mkAfter` targeting `k = r.succ`
      have hsrc : ∀ p : Piece, next p = some (mkBr k) →
          ∃ r : Fin m, r.succ = k ∧
            ((∃ i : Fin n, p = mkInit i ∧ (∃ hne, (Rset i).min' hne = r)) ∨
             (∃ r₀ : Fin m, p = mkAfter r₀ ∧ (∃ hne, (Rgt r₀).min' hne = r))) := by
        intro p hp
        cases p with
        | inl k' =>
          dsimp only [next, mkBr, mkAfter] at hp
          split_ifs at hp
          simp at hp
        | inr p' =>
          cases p' with
          | inl i =>
            dsimp only [next] at hp
            split_ifs at hp with hne
            · cases hp
              exact ⟨(Rset i).min' hne, rfl, Or.inl ⟨i, rfl, hne, rfl⟩⟩
          | inr r₀ =>
            dsimp only [next] at hp
            split_ifs at hp with hne
            · cases hp
              exact ⟨(Rgt r₀).min' hne, rfl, Or.inr ⟨r₀, rfl, hne, rfl⟩⟩
      rcases hsrc p₁ h1 with ⟨r₁, hr₁k, h1'⟩
      rcases hsrc p₂ h2 with ⟨r₂, hr₂k, h2'⟩
      have hr_eq : r₁ = r₂ := Fin.ext (by
        have := congrArg Fin.val (hr₁k.trans hr₂k.symm)
        simpa using this)
      subst hr_eq
      rcases h1' with ⟨i₁, rfl, hne₁, hmin₁⟩ | ⟨r₀₁, rfl, hne₁, hmin₁⟩
      · have hmem₁ := (Rset i₁).min'_mem hne₁
        rw [hmin₁] at hmem₁
        simp only [Rset, Finset.mem_filter, Finset.mem_univ, true_and] at hmem₁
        rcases h2' with ⟨i₂, rfl, hne₂, hmin₂⟩ | ⟨r₀₂, rfl, hne₂, hmin₂⟩
        · have hmem₂ := (Rset i₂).min'_mem hne₂
          rw [hmin₂] at hmem₂
          simp only [Rset, Finset.mem_filter, Finset.mem_univ, true_and] at hmem₂
          rw [← hmem₁, hmem₂]
        · have hmem₂ := (Rgt r₀₂).min'_mem hne₂
          rw [hmin₂] at hmem₂
          simp only [Rgt, Finset.mem_filter, Finset.mem_univ, true_and] at hmem₂
          have hr₀₂_mem : r₀₂ ∈ Rset i₁ := by
            simp only [Rset, Finset.mem_filter, Finset.mem_univ, true_and]
            exact hmem₂.1.symm.trans hmem₁
          have hle := Finset.min'_le (Rset i₁) r₀₂ hr₀₂_mem
          rw [hmin₁] at hle
          exact (not_lt_of_ge hle hmem₂.2).elim
      · have hmem₁ := (Rgt r₀₁).min'_mem hne₁
        rw [hmin₁] at hmem₁
        simp only [Rgt, Finset.mem_filter, Finset.mem_univ, true_and] at hmem₁
        rcases h2' with ⟨i₂, rfl, hne₂, hmin₂⟩ | ⟨r₀₂, rfl, hne₂, hmin₂⟩
        · have hmem₂ := (Rset i₂).min'_mem hne₂
          rw [hmin₂] at hmem₂
          simp only [Rset, Finset.mem_filter, Finset.mem_univ, true_and] at hmem₂
          have hr₀₁_mem : r₀₁ ∈ Rset i₂ := by
            simp only [Rset, Finset.mem_filter, Finset.mem_univ, true_and]
            exact hmem₁.1.symm.trans hmem₂
          have hle := Finset.min'_le (Rset i₂) r₀₁ hr₀₁_mem
          rw [hmin₂] at hle
          exact (not_lt_of_ge hle hmem₁.2).elim
        · have hmem₂ := (Rgt r₀₂).min'_mem hne₂
          rw [hmin₂] at hmem₂
          simp only [Rgt, Finset.mem_filter, Finset.mem_univ, true_and] at hmem₂
          have heq_r0 : r₀₁ = r₀₂ := by
            rcases lt_trichotomy r₀₁ r₀₂ with hlt | rfl | hgt
            · have hr02_in : r₀₂ ∈ Rgt r₀₁ := by
                simp only [Rgt, Finset.mem_filter, Finset.mem_univ, true_and]
                exact ⟨hmem₂.1.symm.trans hmem₁.1, hlt⟩
              have hle := Finset.min'_le (Rgt r₀₁) r₀₂ hr02_in
              rw [hmin₁] at hle
              exact (not_lt_of_ge hle hmem₂.2).elim
            · rfl
            · have hr01_in : r₀₁ ∈ Rgt r₀₂ := by
                simp only [Rgt, Finset.mem_filter, Finset.mem_univ, true_and]
                exact ⟨hmem₁.1.symm.trans hmem₂.1, hgt⟩
              have hle := Finset.min'_le (Rgt r₀₂) r₀₁ hr01_in
              rw [hmin₂] at hle
              exact (not_lt_of_ge hle hmem₁.2).elim
          rw [heq_r0]
    | inr q' =>
      cases q' with
      | inl i =>
        cases p₁ with
        | inl k => dsimp only [next, mkAfter] at h1; split_ifs at h1; cases h1
        | inr p₁' => cases p₁' <;> dsimp only [next, mkBr] at h1 <;> split_ifs at h1 <;> cases h1
      | inr r =>
        have hbr_only : ∀ p : Piece, next p = some (mkAfter r) → p = mkBr r.castSucc := by
          intro p hp
          cases p with
          | inl k =>
            dsimp only [next, mkAfter] at hp
            split_ifs at hp with hk
            cases hp; exact congrArg mkBr (Fin.ext rfl)
          | inr p' =>
            cases p' <;> dsimp only [next, mkBr, mkAfter] at hp <;> split_ifs at hp <;> simp at hp
        rw [hbr_only p₁ h1, hbr_only p₂ h2]
  -- Define path `pathOf p` and interval endpoints for each piece
  let segLo : (Fin n ⊕ Fin m) → ℝ := fun s =>
    match s with
    | Sum.inl _ => 0
    | Sum.inr r => b' r
  let segHi : (Fin n ⊕ Fin m) → ℝ := fun s =>
    match s with
    | Sum.inl i => if hne : (Rset i).Nonempty then a' ((Rset i).min' hne) else 1
    | Sum.inr r => if hne : (Rgt r).Nonempty then a' ((Rgt r).min' hne) else 1
  let segArc : (Fin n ⊕ Fin m) → Fin n := fun s =>
    match s with
    | Sum.inl i => i
    | Sum.inr r => tr.idx r
  have hseg_lo_I : ∀ s, segLo s ∈ I_unit := by
    rintro (i | r)
    · exact zero_mem_I_unit
    · exact hb'I r
  have hseg_hi_I : ∀ s, segHi s ∈ I_unit := by
    rintro (i | r)
    · dsimp only [segHi]; split_ifs; exact ha'I _; exact one_mem_I_unit
    · dsimp only [segHi]; split_ifs; exact ha'I _; exact one_mem_I_unit
  have hseg_le : ∀ s, segLo s ≤ segHi s := by
    rintro (i | r)
    · exact (hseg_hi_I (Sum.inl i)).1
    · dsimp only [segLo, segHi]
      split_ifs with hne
      · have hmem := (Rgt r).min'_mem hne
        simp only [Rgt, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
        exact hb'a'_le r ((Rgt r).min' hne) hmem.2 hmem.1.symm
      · exact (hb'I r).2
  let pathOf : Piece → ℝ → ℂ := fun p =>
    match p with
    | Sum.inl k => br k
    | Sum.inr s => pathSub (γ (segArc s)) (segLo s) (segHi s)
  have hpath_cont : ∀ p : Piece, ContinuousOn (pathOf p) I_unit := by
    rintro (k | s)
    · exact hbr_c k
    · exact pathSub_continuousOn (hseg_lo_I s) (hseg_hi_I s) (hγc (segArc s))
  have hpath_maps_S : ∀ p : Piece, Set.MapsTo (pathOf p) I_unit S := by
    rintro (k | s) t ht
    · change br k t ∈ S
      rcases hbr_img k (br k t) ⟨t, ht, rfl⟩ with hW | ⟨hk0, heq⟩ | ⟨hkm, heq⟩
      · exact (hW_sub_O k hW).1
      · rw [heq, hbr_0γ k hk0]
        exact hγS _ (ha'I _)
      · rw [heq, hbr_1γ k hkm]
        exact hγS _ (hb'I _)
    · exact hγS (segArc s) (by
        exact ⟨by nlinarith [ht.1, ht.2, (hseg_lo_I s).1, (hseg_hi_I s).1],
               by nlinarith [ht.1, ht.2, (hseg_lo_I s).2, (hseg_hi_I s).2]⟩)
  have hpath_join : ∀ p q : Piece, next p = some q → pathOf p 1 = pathOf q 0 := by
    intro p q hnq
    cases p with
    | inl k =>
      dsimp only [next] at hnq
      split_ifs at hnq with hk
      cases hnq
      dsimp only [pathOf, mkAfter, segArc, segLo]
      rw [pathSub_zero]
      exact hbr_1γ k hk
    | inr s =>
      cases s with
      | inl i =>
        dsimp only [next] at hnq
        split_ifs at hnq with hne
        cases hnq
        set r0 := (Rset i).min' hne
        have hr0_idx : tr.idx r0 = i := by
          have := (Rset i).min'_mem hne
          simp only [Rset, Finset.mem_filter, Finset.mem_univ, true_and] at this
          exact this
        dsimp only [pathOf, mkBr, segArc, segHi]
        rw [pathSub_one]
        simp only [hne, ↓reduceDIte]
        have hpos : 0 < (r0.succ).1 := Nat.succ_pos r0.1
        rw [hbr_0γ r0.succ hpos]
        have hfin : (⟨(r0.succ).1 - 1, by omega⟩ : Fin m) = r0 := Fin.ext (by simp)
        rw [hfin, hr0_idx]
      | inr r =>
        dsimp only [next] at hnq
        split_ifs at hnq with hne
        cases hnq
        set r0 := (Rgt r).min' hne
        have hr0_idx : tr.idx r0 = tr.idx r := by
          have := (Rgt r).min'_mem hne
          simp only [Rgt, Finset.mem_filter, Finset.mem_univ, true_and] at this
          exact this.1
        dsimp only [pathOf, mkBr, segArc, segHi]
        rw [pathSub_one]
        simp only [hne, ↓reduceDIte]
        have hpos : 0 < (r0.succ).1 := Nat.succ_pos r0.1
        rw [hbr_0γ r0.succ hpos]
        have hfin : (⟨(r0.succ).1 - 1, by omega⟩ : Fin m) = r0 := Fin.ext (by simp)
        rw [hfin, hr0_idx]
  have hpath_endB : ∀ p : Piece, next p = none → pathOf p 1 ∈ B := by
    intro p hnone
    cases p with
    | inl k =>
      dsimp only [next] at hnone
      split_ifs at hnone with hk
      exact hbr_1B k (by omega)
    | inr s =>
      cases s with
      | inl i =>
        dsimp only [next] at hnone
        split_ifs at hnone with hne
        dsimp only [pathOf, segArc, segHi]
        rw [pathSub_one]
        simp only [hne, ↓reduceDIte]
        exact hγ1 i
      | inr r =>
        dsimp only [next] at hnone
        split_ifs at hnone with hne
        dsimp only [pathOf, segArc, segHi]
        rw [pathSub_one]
        simp only [hne, ↓reduceDIte]
        exact hγ1 (tr.idx r)
  -- Key geometric lemma: intersecting piece images forces a `next` chain of length ≤ 2
  have hgeom_rel : ∀ p₁ p₂ : Piece,
      (pathOf p₁ '' I_unit ∩ pathOf p₂ '' I_unit).Nonempty →
      p₁ = p₂ ∨ next p₁ = some p₂ ∨ next p₂ = some p₁ ∨
      (∃ q, next p₁ = some q ∧ next q = some p₂) ∨
      (∃ q, next p₂ = some q ∧ next q = some p₁) := by
    have hseg_img : ∀ s : Fin n ⊕ Fin m, ∀ z ∈ pathOf (Sum.inr s) '' I_unit,
        ∃ t ∈ Set.Icc (segLo s) (segHi s), z = γ (segArc s) t := by
      intro s z hz
      rcases hz with ⟨r, hr, rfl⟩
      rcases pathSub_mapsTo_Icc (γ := γ (segArc s)) (hseg_le s) hr with ⟨t, ht, hteq⟩
      exact ⟨t, ht, hteq.symm⟩
    have hseg_I : ∀ s : Fin n ⊕ Fin m, Set.Icc (segLo s) (segHi s) ⊆ I_unit :=
      fun s _ ht => ⟨(hseg_lo_I s).1.trans ht.1, ht.2.trans (hseg_hi_I s).2⟩
    -- Helper: if `a' r ∈ [segLo s, segHi s]` with `segArc s = tr.idx r`, then `next (Sum.inr s) = some (mkBr r.succ)`
    have hseg_hit_a : ∀ (s : Fin n ⊕ Fin m) (r : Fin m),
        segArc s = tr.idx r → a' r ∈ Set.Icc (segLo s) (segHi s) →
        next (Sum.inr s) = some (mkBr r.succ) := by
      intro s r harc ha_in
      cases s with
      | inl i =>
        dsimp only [segArc] at harc
        have hr_in : r ∈ Rset i := by
          simp only [Rset, Finset.mem_filter, Finset.mem_univ, true_and, harc]
        have hne : (Rset i).Nonempty := ⟨r, hr_in⟩
        set r0 := (Rset i).min' hne
        have hr0_le : r0 ≤ r := Finset.min'_le (Rset i) r hr_in
        have hr0_eq : r0 = r := by
          rcases eq_or_lt_of_le hr0_le with heq | hlt
          · exact heq
          · exfalso
            have hr0_idx : tr.idx r0 = i := by
              have := (Rset i).min'_mem hne
              simp only [Rset, Finset.mem_filter, Finset.mem_univ, true_and] at this
              exact this
            have hlt_a : a' r0 < a' r := ha'_strict r0 r hlt (hr0_idx.trans harc)
            have hhi : segHi (Sum.inl i) = a' r0 := by simp [segHi, hne, r0]
            linarith [ha_in.2]
        dsimp only [next]
        simp only [hne, ↓reduceDIte]
        exact congrArg (fun x : Fin m => some (mkBr x.succ)) hr0_eq
      | inr r₀ =>
        dsimp only [segArc] at harc
        have hr₀_lt : r₀ < r := by
          by_contra hge
          have hrle : r ≤ r₀ := le_of_not_gt hge
          have hlt : a' r < b' r₀ := by
            rcases eq_or_lt_of_le hrle with rfl | hlt
            · exact ha'b' r
            · exact lt_trans (ha'b' r) (hb'_strict r r₀ hlt harc.symm)
          linarith [ha_in.1]
        have hr_in : r ∈ Rgt r₀ := by
          simp only [Rgt, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨harc.symm, hr₀_lt⟩
        have hne : (Rgt r₀).Nonempty := ⟨r, hr_in⟩
        set r1 := (Rgt r₀).min' hne
        have hr1_le : r1 ≤ r := Finset.min'_le (Rgt r₀) r hr_in
        have hr1_eq : r1 = r := by
          rcases eq_or_lt_of_le hr1_le with heq | hlt
          · exact heq
          · exfalso
            have hr1_idx : tr.idx r1 = tr.idx r₀ := by
              have := (Rgt r₀).min'_mem hne
              simp only [Rgt, Finset.mem_filter, Finset.mem_univ, true_and] at this
              exact this.1
            have hlt_a : a' r1 < a' r := ha'_strict r1 r hlt (hr1_idx.trans harc)
            have hhi : segHi (Sum.inr r₀) = a' r1 := by simp [segHi, hne, r1]
            linarith [ha_in.2]
        dsimp only [next]
        simp only [hne, ↓reduceDIte]
        exact congrArg (fun x : Fin m => some (mkBr x.succ)) hr1_eq
    -- Helper: if `b' r ∈ [segLo s, segHi s]` with `segArc s = tr.idx r`, then `s = Sum.inr r`
    have hseg_hit_b : ∀ (s : Fin n ⊕ Fin m) (r : Fin m),
        segArc s = tr.idx r → b' r ∈ Set.Icc (segLo s) (segHi s) → s = Sum.inr r := by
      intro s r harc hb_in
      cases s with
      | inl i =>
        exfalso
        dsimp only [segArc] at harc
        have hr_in : r ∈ Rset i := by
          simp only [Rset, Finset.mem_filter, Finset.mem_univ, true_and, harc]
        have hne : (Rset i).Nonempty := ⟨r, hr_in⟩
        set r0 := (Rset i).min' hne
        have hr0_le : r0 ≤ r := Finset.min'_le (Rset i) r hr_in
        have hr0_idx : tr.idx r0 = i := by
          have := (Rset i).min'_mem hne
          simp only [Rset, Finset.mem_filter, Finset.mem_univ, true_and] at this
          exact this
        have hhi : segHi (Sum.inl i) = a' r0 := by simp [segHi, hne, r0]
        have ha_le : a' r0 ≤ a' r := by
          rcases eq_or_lt_of_le hr0_le with rfl | hlt
          · exact le_rfl
          · exact (ha'_strict r0 r hlt (hr0_idx.trans harc)).le
        linarith [hb_in.2, ha'b' r]
      | inr r₀ =>
        dsimp only [segArc] at harc
        rcases lt_trichotomy r₀ r with hlt | rfl | hgt
        · exfalso
          have hr_in : r ∈ Rgt r₀ := by
            simp only [Rgt, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨harc.symm, hlt⟩
          have hne : (Rgt r₀).Nonempty := ⟨r, hr_in⟩
          set r1 := (Rgt r₀).min' hne
          have hr1_le : r1 ≤ r := Finset.min'_le (Rgt r₀) r hr_in
          have hr1_idx : tr.idx r1 = tr.idx r₀ := by
            have := (Rgt r₀).min'_mem hne
            simp only [Rgt, Finset.mem_filter, Finset.mem_univ, true_and] at this
            exact this.1
          have hhi : segHi (Sum.inr r₀) = a' r1 := by simp [segHi, hne, r1]
          have ha_le : a' r1 ≤ a' r := by
            rcases eq_or_lt_of_le hr1_le with rfl | hlt1
            · exact le_rfl
            · exact (ha'_strict r1 r hlt1 (hr1_idx.trans harc)).le
          linarith [hb_in.2, ha'b' r]
        · rfl
        · exfalso
          have hblt : b' r < b' r₀ := hb'_strict r r₀ hgt harc.symm
          linarith [hb_in.1]
    -- Helper: bridge-to-segment intersection
    have hbr_seg : ∀ (k : Fin (m + 1)) (s : Fin n ⊕ Fin m),
        (pathOf (mkBr k) '' I_unit ∩ pathOf (Sum.inr s) '' I_unit).Nonempty →
        next (mkBr k) = some (Sum.inr s) ∨ next (Sum.inr s) = some (mkBr k) := by
      intro k s ⟨z, hzbr, hzseg⟩
      rcases hseg_img s z hzseg with ⟨t, ht, rfl⟩
      have htI : t ∈ I_unit := hseg_I s ht
      have hzΓ : γ (segArc s) t ∈ Γ := Set.mem_iUnion.mpr ⟨segArc s, t, htI, rfl⟩
      rcases hbr_img k (γ (segArc s) t) hzbr with hW | ⟨hk0, heq⟩ | ⟨hkm, heq⟩
      · exact ((hW_sub_O k hW).2 hzΓ).elim
      · rw [hbr_0γ k hk0] at heq
        set r : Fin m := ⟨k.1 - 1, by omega⟩
        have harc : segArc s = tr.idx r := by
          by_contra hne
          exact Set.disjoint_left.mp (hγdisj (segArc s) (tr.idx r) hne)
            ⟨t, htI, rfl⟩ ⟨a' r, ha'I r, heq.symm⟩
        have hteq : t = a' r := hγinj (tr.idx r) htI (ha'I r) (harc ▸ heq)
        have hnext_s := hseg_hit_a s r harc (hteq ▸ ht)
        have hrk : r.succ = k := Fin.ext (by simp [r]; omega)
        exact Or.inr (hrk ▸ hnext_s)
      · rw [hbr_1γ k hkm] at heq
        set r : Fin m := ⟨k.1, hkm⟩
        have harc : segArc s = tr.idx r := by
          by_contra hne
          exact Set.disjoint_left.mp (hγdisj (segArc s) (tr.idx r) hne)
            ⟨t, htI, rfl⟩ ⟨b' r, hb'I r, heq.symm⟩
        have hteq : t = b' r := hγinj (tr.idx r) htI (hb'I r) (harc ▸ heq)
        have hseq : s = Sum.inr r := hseg_hit_b s r harc (hteq ▸ ht)
        left
        dsimp only [next, mkBr, mkAfter]
        simp only [hkm, ↓reduceDIte, hseq]
        rfl
    intro p₁ p₂ hne
    cases p₁ with
    | inl k₁ =>
      cases p₂ with
      | inl k₂ =>
        by_cases hk : k₁ = k₂
        · exact Or.inl (congrArg mkBr hk)
        · rcases hne with ⟨z, hz1, hz2⟩
          rcases hbr_img k₁ z hz1 with hW1 | ⟨hk10, hz1eq⟩ | ⟨hk1m, hz1eq⟩
          · rcases hbr_img k₂ z hz2 with hW2 | ⟨hk20, hz2eq⟩ | ⟨hk2m, hz2eq⟩
            · exact (Set.disjoint_left.mp (hW_disj k₁ k₂ hk) hW1 hW2).elim
            · exfalso
              rw [hz2eq, hbr_0γ k₂ hk20] at hW1
              exact (hW_sub_O k₁ hW1).2 (Set.mem_iUnion.mpr ⟨_, a' _, ha'I _, rfl⟩)
            · exfalso
              rw [hz2eq, hbr_1γ k₂ hk2m] at hW1
              exact (hW_sub_O k₁ hW1).2 (Set.mem_iUnion.mpr ⟨_, b' _, hb'I _, rfl⟩)
          · rw [hbr_0γ k₁ hk10] at hz1eq
            set r₁ : Fin m := ⟨k₁.1 - 1, by omega⟩
            rcases hbr_img k₂ z hz2 with hW2 | ⟨hk20, hz2eq⟩ | ⟨hk2m, hz2eq⟩
            · exfalso
              rw [hz1eq] at hW2
              exact (hW_sub_O k₂ hW2).2 (Set.mem_iUnion.mpr ⟨_, a' _, ha'I _, rfl⟩)
            · exfalso
              rw [hbr_0γ k₂ hk20] at hz2eq
              set r₂ : Fin m := ⟨k₂.1 - 1, by omega⟩
              have heqγ : γ (tr.idx r₁) (a' r₁) = γ (tr.idx r₂) (a' r₂) := hz1eq.symm.trans hz2eq
              have hidx : tr.idx r₁ = tr.idx r₂ := by
                by_contra hne_i
                exact Set.disjoint_left.mp (hγdisj _ _ hne_i)
                  ⟨a' r₁, ha'I r₁, rfl⟩ ⟨a' r₂, ha'I r₂, heqγ.symm⟩
              have haeq : a' r₁ = a' r₂ := hγinj (tr.idx r₂) (ha'I r₁) (ha'I r₂) (hidx ▸ heqγ)
              rcases lt_trichotomy r₁ r₂ with hlt | heqr | hgt
              · exact ne_of_lt (ha'_strict r₁ r₂ hlt hidx) haeq
              · exact hk (Fin.ext (by
                  have := congrArg Fin.val heqr
                  dsimp [r₁, r₂] at this; omega))
              · exact ne_of_gt (ha'_strict r₂ r₁ hgt hidx.symm) haeq
            · rw [hbr_1γ k₂ hk2m] at hz2eq
              set r₂ : Fin m := ⟨k₂.1, hk2m⟩
              have heqγ : γ (tr.idx r₁) (a' r₁) = γ (tr.idx r₂) (b' r₂) := hz1eq.symm.trans hz2eq
              have hidx : tr.idx r₁ = tr.idx r₂ := by
                by_contra hne_i
                exact Set.disjoint_left.mp (hγdisj _ _ hne_i)
                  ⟨a' r₁, ha'I r₁, rfl⟩ ⟨b' r₂, hb'I r₂, heqγ.symm⟩
              have habeq : a' r₁ = b' r₂ := hγinj (tr.idx r₂) (ha'I r₁) (hb'I r₂) (hidx ▸ heqγ)
              have hr21 : r₂ < r₁ := by
                by_contra hge
                rcases eq_or_lt_of_le (le_of_not_gt hge) with heqr | hlt
                · rw [heqr] at habeq; linarith [ha'b' r₂]
                · linarith [ha'b' r₁, hb'_strict r₁ r₂ hlt hidx]
              have hr1_in : r₁ ∈ Rgt r₂ := by
                simp only [Rgt, Finset.mem_filter, Finset.mem_univ, true_and]
                exact ⟨hidx, hr21⟩
              have hne_gt : (Rgt r₂).Nonempty := ⟨r₁, hr1_in⟩
              set rstar := (Rgt r₂).min' hne_gt
              have hrstar_eq : rstar = r₁ := by
                rcases eq_or_lt_of_le (Finset.min'_le (Rgt r₂) r₁ hr1_in) with heq | hlt
                · exact heq
                · exfalso
                  have hrstar_mem := (Rgt r₂).min'_mem hne_gt
                  simp only [Rgt, Finset.mem_filter, Finset.mem_univ, true_and] at hrstar_mem
                  have h1 : b' r₂ ≤ a' rstar := hb'a'_le r₂ rstar hrstar_mem.2 hrstar_mem.1.symm
                  have h2 : a' rstar < a' r₁ := ha'_strict rstar r₁ hlt (hrstar_mem.1.trans hidx.symm)
                  linarith
              refine Or.inr (Or.inr (Or.inr (Or.inr ⟨mkAfter r₂, ?_, ?_⟩)))
              · dsimp only [next, mkAfter]; simp only [hk2m, ↓reduceDIte]; rfl
              · dsimp only [next, mkAfter, mkBr]
                simp only [hne_gt, ↓reduceDIte]
                have hfin : ((Rgt r₂).min' hne_gt).succ = k₁ := by
                  change rstar.succ = k₁
                  rw [hrstar_eq]
                  exact Fin.ext (by simp [r₁]; omega)
                exact congrArg (some ∘ mkBr) hfin
          · rw [hbr_1γ k₁ hk1m] at hz1eq
            set r₁ : Fin m := ⟨k₁.1, hk1m⟩
            rcases hbr_img k₂ z hz2 with hW2 | ⟨hk20, hz2eq⟩ | ⟨hk2m, hz2eq⟩
            · exfalso
              rw [hz1eq] at hW2
              exact (hW_sub_O k₂ hW2).2 (Set.mem_iUnion.mpr ⟨_, b' _, hb'I _, rfl⟩)
            · rw [hbr_0γ k₂ hk20] at hz2eq
              set r₂ : Fin m := ⟨k₂.1 - 1, by omega⟩
              have heqγ : γ (tr.idx r₁) (b' r₁) = γ (tr.idx r₂) (a' r₂) := hz1eq.symm.trans hz2eq
              have hidx : tr.idx r₁ = tr.idx r₂ := by
                by_contra hne_i
                exact Set.disjoint_left.mp (hγdisj _ _ hne_i)
                  ⟨b' r₁, hb'I r₁, rfl⟩ ⟨a' r₂, ha'I r₂, heqγ.symm⟩
              have hbaeq : b' r₁ = a' r₂ := hγinj (tr.idx r₂) (hb'I r₁) (ha'I r₂) (hidx ▸ heqγ)
              have hr12 : r₁ < r₂ := by
                by_contra hge
                rcases eq_or_lt_of_le (le_of_not_gt hge) with heqr | hlt
                · rw [heqr] at hbaeq; linarith [ha'b' r₁]
                · linarith [ha'b' r₂, hb'_strict r₂ r₁ hlt hidx.symm]
              have hr2_in : r₂ ∈ Rgt r₁ := by
                simp only [Rgt, Finset.mem_filter, Finset.mem_univ, true_and]
                exact ⟨hidx.symm, hr12⟩
              have hne_gt : (Rgt r₁).Nonempty := ⟨r₂, hr2_in⟩
              set rstar := (Rgt r₁).min' hne_gt
              have hrstar_eq : rstar = r₂ := by
                rcases eq_or_lt_of_le (Finset.min'_le (Rgt r₁) r₂ hr2_in) with heq | hlt
                · exact heq
                · exfalso
                  have hrstar_mem := (Rgt r₁).min'_mem hne_gt
                  simp only [Rgt, Finset.mem_filter, Finset.mem_univ, true_and] at hrstar_mem
                  have h1 : b' r₁ ≤ a' rstar := hb'a'_le r₁ rstar hrstar_mem.2 hrstar_mem.1.symm
                  have h2 : a' rstar < a' r₂ := ha'_strict rstar r₂ hlt (hrstar_mem.1.trans hidx)
                  linarith
              refine Or.inr (Or.inr (Or.inr (Or.inl ⟨mkAfter r₁, ?_, ?_⟩)))
              · dsimp only [next, mkAfter]; simp only [hk1m, ↓reduceDIte]; rfl
              · dsimp only [next, mkAfter, mkBr]
                simp only [hne_gt, ↓reduceDIte]
                have hfin : ((Rgt r₁).min' hne_gt).succ = k₂ := by
                  change rstar.succ = k₂
                  rw [hrstar_eq]
                  exact Fin.ext (by simp [r₂]; omega)
                exact congrArg (some ∘ mkBr) hfin
            · exfalso
              rw [hbr_1γ k₂ hk2m] at hz2eq
              set r₂ : Fin m := ⟨k₂.1, hk2m⟩
              have heqγ : γ (tr.idx r₁) (b' r₁) = γ (tr.idx r₂) (b' r₂) := hz1eq.symm.trans hz2eq
              have hidx : tr.idx r₁ = tr.idx r₂ := by
                by_contra hne_i
                exact Set.disjoint_left.mp (hγdisj _ _ hne_i)
                  ⟨b' r₁, hb'I r₁, rfl⟩ ⟨b' r₂, hb'I r₂, heqγ.symm⟩
              have hbeq : b' r₁ = b' r₂ := hγinj (tr.idx r₂) (hb'I r₁) (hb'I r₂) (hidx ▸ heqγ)
              rcases lt_trichotomy r₁ r₂ with hlt | heqr | hgt
              · exact ne_of_lt (hb'_strict r₁ r₂ hlt hidx) hbeq
              · exact hk (Fin.ext (by
                  have := congrArg Fin.val heqr
                  dsimp [r₁, r₂] at this; exact this))
              · exact ne_of_gt (hb'_strict r₂ r₁ hgt hidx.symm) hbeq
      | inr s₂ =>
        rcases hbr_seg k₁ s₂ hne with h1 | h2
        · exact Or.inr (Or.inl h1)
        · exact Or.inr (Or.inr (Or.inl h2))
    | inr s₁ =>
      cases p₂ with
      | inl k₂ =>
        rcases hbr_seg k₂ s₁ (by rwa [Set.inter_comm]) with h1 | h2
        · exact Or.inr (Or.inr (Or.inl h1))
        · exact Or.inr (Or.inl h2)
      | inr s₂ =>
        left
        by_contra hne_s
        rcases hne with ⟨z, hz1, hz2⟩
        rcases hseg_img s₁ z hz1 with ⟨t₁, ht₁, hz1eq⟩
        rcases hseg_img s₂ z hz2 with ⟨t₂, ht₂, hz2eq⟩
        have heqγ : γ (segArc s₁) t₁ = γ (segArc s₂) t₂ := hz1eq.symm.trans hz2eq
        have harc : segArc s₁ = segArc s₂ := by
          by_contra hne_i
          exact Set.disjoint_left.mp (hγdisj _ _ hne_i)
            ⟨t₁, hseg_I s₁ ht₁, rfl⟩ ⟨t₂, hseg_I s₂ ht₂, heqγ.symm⟩
        have hteq : t₁ = t₂ := hγinj (segArc s₂) (hseg_I s₁ ht₁) (hseg_I s₂ ht₂) (harc ▸ heqγ)
        subst hteq
        cases s₁ with
        | inl i₁ =>
          cases s₂ with
          | inl i₂ => exact hne_s (congrArg Sum.inr (congrArg Sum.inl harc))
          | inr r₂ =>
            dsimp only [segArc] at harc
            have hr2_in : r₂ ∈ Rset i₁ := by
              simp only [Rset, Finset.mem_filter, Finset.mem_univ, true_and, harc]
            have hne_i : (Rset i₁).Nonempty := ⟨r₂, hr2_in⟩
            set r0 := (Rset i₁).min' hne_i
            have hr0_le : r0 ≤ r₂ := Finset.min'_le (Rset i₁) r₂ hr2_in
            have hr0_idx : tr.idx r0 = i₁ := by
              have := (Rset i₁).min'_mem hne_i
              simp only [Rset, Finset.mem_filter, Finset.mem_univ, true_and] at this
              exact this
            have ha_le : a' r0 ≤ a' r₂ := by
              rcases eq_or_lt_of_le hr0_le with rfl | hlt
              · exact le_rfl
              · exact (ha'_strict r0 r₂ hlt (hr0_idx.trans harc)).le
            have hhi : segHi (Sum.inl i₁) = a' r0 := by simp [segHi, hne_i, r0]
            linarith [ht₁.2, ht₂.1, ha'b' r₂]
        | inr r₁ =>
          cases s₂ with
          | inl i₂ =>
            dsimp only [segArc] at harc
            have hr1_in : r₁ ∈ Rset i₂ := by
              simp only [Rset, Finset.mem_filter, Finset.mem_univ, true_and, harc]
            have hne_i : (Rset i₂).Nonempty := ⟨r₁, hr1_in⟩
            set r0 := (Rset i₂).min' hne_i
            have hr0_le : r0 ≤ r₁ := Finset.min'_le (Rset i₂) r₁ hr1_in
            have hr0_idx : tr.idx r0 = i₂ := by
              have := (Rset i₂).min'_mem hne_i
              simp only [Rset, Finset.mem_filter, Finset.mem_univ, true_and] at this
              exact this
            have ha_le : a' r0 ≤ a' r₁ := by
              rcases eq_or_lt_of_le hr0_le with rfl | hlt
              · exact le_rfl
              · exact (ha'_strict r0 r₁ hlt (hr0_idx.trans harc.symm)).le
            have hhi : segHi (Sum.inl i₂) = a' r0 := by simp [segHi, hne_i, r0]
            linarith [ht₁.1, ht₂.2, ha'b' r₁]
          | inr r₂ =>
            dsimp only [segArc] at harc
            rcases lt_trichotomy r₁ r₂ with hlt | rfl | hgt
            · have hr2_in : r₂ ∈ Rgt r₁ := by
                simp only [Rgt, Finset.mem_filter, Finset.mem_univ, true_and]
                exact ⟨harc.symm, hlt⟩
              have hne_gt : (Rgt r₁).Nonempty := ⟨r₂, hr2_in⟩
              set r0 := (Rgt r₁).min' hne_gt
              have hr0_le : r0 ≤ r₂ := Finset.min'_le (Rgt r₁) r₂ hr2_in
              have hr0_idx : tr.idx r0 = tr.idx r₁ := by
                have := (Rgt r₁).min'_mem hne_gt
                simp only [Rgt, Finset.mem_filter, Finset.mem_univ, true_and] at this
                exact this.1
              have ha_le : a' r0 ≤ a' r₂ := by
                rcases eq_or_lt_of_le hr0_le with rfl | hlt0
                · exact le_rfl
                · exact (ha'_strict r0 r₂ hlt0 (hr0_idx.trans harc)).le
              have hhi : segHi (Sum.inr r₁) = a' r0 := by simp [segHi, hne_gt, r0]
              linarith [ht₁.2, ht₂.1, ha'b' r₂]
            · exact hne_s rfl
            · have hr1_in : r₁ ∈ Rgt r₂ := by
                simp only [Rgt, Finset.mem_filter, Finset.mem_univ, true_and]
                exact ⟨harc, hgt⟩
              have hne_gt : (Rgt r₂).Nonempty := ⟨r₁, hr1_in⟩
              set r0 := (Rgt r₂).min' hne_gt
              have hr0_le : r0 ≤ r₁ := Finset.min'_le (Rgt r₂) r₁ hr1_in
              have hr0_idx : tr.idx r0 = tr.idx r₂ := by
                have := (Rgt r₂).min'_mem hne_gt
                simp only [Rgt, Finset.mem_filter, Finset.mem_univ, true_and] at this
                exact this.1
              have ha_le : a' r0 ≤ a' r₁ := by
                rcases eq_or_lt_of_le hr0_le with rfl | hlt0
                · exact le_rfl
                · exact (ha'_strict r0 r₁ hlt0 (hr0_idx.trans harc.symm)).le
              have hhi : segHi (Sum.inr r₂) = a' r0 := by simp [segHi, hne_gt, r0]
              linarith [ht₁.1, ht₂.2, ha'b' r₁]
  -- Enumerate the `n + 1` sources: `0 ↦ mkBr 0`, `i.succ ↦ mkInit i`
  let src : Fin (n + 1) → Piece := Fin.cases (mkBr 0) mkInit
  have hsrc_inj : Function.Injective src := by
    intro a b hab
    refine Fin.cases (motive := fun a => src a = src b → a = b) ?_ ?_ a hab
    · refine Fin.cases (motive := fun b => src 0 = src b → 0 = b) (fun _ => rfl) (fun j h => ?_) b
      simp [src, mkBr, mkInit] at h
    · intro i
      refine Fin.cases (motive := fun b => src i.succ = src b → i.succ = b) (fun h => ?_) (fun j h => ?_) b
      · simp [src, mkBr, mkInit] at h
      · simp only [src, Fin.cases_succ, mkInit] at h
        cases h; rfl
  have hsrc_no_pred : ∀ j : Fin (n + 1), ∀ p : Piece, next p ≠ some (src j) := by
    intro j p hp
    refine Fin.cases (motive := fun j => next p = some (src j) → False) ?_ ?_ j hp
    · intro h
      cases p with
      | inl k => dsimp only [next, src, Fin.cases_zero, mkBr, mkAfter] at h; split_ifs at h; cases h
      | inr s =>
        cases s with
        | inl i =>
          dsimp only [next, src, Fin.cases_zero, mkBr] at h
          split_ifs at h with hne
          cases h
        | inr r =>
          dsimp only [next, src, Fin.cases_zero, mkBr] at h
          split_ifs at h with hne
          cases h
    · intro i h
      cases p with
      | inl k => dsimp only [next, src, Fin.cases_succ, mkInit, mkAfter] at h; split_ifs at h; cases h
      | inr s => cases s <;> dsimp only [next, src, Fin.cases_succ, mkInit, mkBr] at h <;> split_ifs at h <;> cases h
  have hsrc_startA : ∀ j : Fin (n + 1), pathOf (src j) 0 ∈ A := by
    intro j
    refine Fin.cases ?_ ?_ j
    · exact hbr_0A 0 rfl
    · intro i
      dsimp only [src, Fin.cases_succ, mkInit, pathOf, segArc, segLo]
      rw [pathSub_zero]
      exact hγ0 i
  -- Build one injective arc per source `j : Fin (n + 1)`
  have hex_arc : ∀ j : Fin (n + 1), ∃ η : ℝ → ℂ,
      ContinuousOn η I_unit ∧ Set.InjOn η I_unit ∧ Set.MapsTo η I_unit S ∧
      η 0 ∈ A ∧ η 1 ∈ B ∧
      η '' I_unit ⊆ ⋃ q ∈ walkList next bound (src j), pathOf q '' I_unit := by
    intro j
    obtain ⟨η0, hη0c, hη00, hη01, hη0img⟩ :=
      walkList_concat_path next rank bound hrank hbdd pathOf hpath_cont hpath_join hpath_endB (src j)
    have hη0A : η0 0 ∈ A := hη00 ▸ hsrc_startA j
    have hη0ne : η0 0 ≠ η0 1 := fun heq => Set.disjoint_left.mp hAB hη0A (heq ▸ hη01)
    obtain ⟨η, hηc, hηinj, hηsub, hη0, hη1⟩ := exists_inj_arc_of_path hη0c hη0ne
    have hηwalk : η '' I_unit ⊆ ⋃ q ∈ walkList next bound (src j), pathOf q '' I_unit :=
      hηsub.trans hη0img
    refine ⟨η, hηc, hηinj, ?_, hη0 ▸ hη0A, hη1 ▸ hη01, hηwalk⟩
    intro t ht
    rcases Set.mem_iUnion.mp (hηwalk ⟨t, ht, rfl⟩) with ⟨q, hq⟩
    rcases Set.mem_iUnion.mp hq with ⟨_, ⟨r, hr, hr_eq⟩⟩
    rw [← hr_eq]
    exact hpath_maps_S q hr
  choose η hηc hηinj hηS hηA hηB hηwalk using hex_arc
  refine ⟨η, fun j => ⟨hηc j, hηinj j, hηS j, hηA j, hηB j⟩, fun j₁ j₂ hne => ?_⟩
  rw [Set.disjoint_left]
  intro z hz₁ hz₂
  rcases Set.mem_iUnion.mp (hηwalk j₁ hz₁) with ⟨p₁, hp₁⟩
  rcases Set.mem_iUnion.mp hp₁ with ⟨hp₁mem, hzp₁⟩
  rcases Set.mem_iUnion.mp (hηwalk j₂ hz₂) with ⟨p₂, hp₂⟩
  rcases Set.mem_iUnion.mp hp₂ with ⟨hp₂mem, hzp₂⟩
  have hdisj_walk := walkList_disjoint_of_sources next hnext_inj
    (hsrc_no_pred j₁) (hsrc_no_pred j₂) (fun heq => hne (hsrc_inj heq)) bound
  rcases hgeom_rel p₁ p₂ ⟨z, hzp₁, hzp₂⟩ with
    rfl | h12 | h21 | ⟨q, h1q, hq2⟩ | ⟨q, h2q, hq1⟩
  · exact hdisj_walk p₁ hp₁mem hp₂mem
  · exact hdisj_walk p₂ (walkList_closed_next next rank bound hrank hbdd hp₁mem h12) hp₂mem
  · exact hdisj_walk p₁ hp₁mem (walkList_closed_next next rank bound hrank hbdd hp₂mem h21)
  · have hq1 := walkList_closed_next next rank bound hrank hbdd hp₁mem h1q
    exact hdisj_walk p₂ (walkList_closed_next next rank bound hrank hbdd hq1 hq2) hp₂mem
  · have hq2 := walkList_closed_next next rank bound hrank hbdd hp₂mem h2q
    exact hdisj_walk p₁ hp₁mem (walkList_closed_next next rank bound hrank hbdd hq2 hq1)

/-- Peano Menger n-arc theorem for any Peano continuum `S = X_c '' [0, u]` in `ℂ`
    and disjoint closed sets `A, B ⊆ ℂ`. -/
theorem peano_menger_closed
    {X_c : ℝ → ℂ} (hX : Continuous X_c) {u : ℝ} (hu : 0 ≤ u)
    {A B : Set ℂ} (hA : IsClosed A) (hB : IsClosed B) (hAB : Disjoint A B) (n : ℕ) :
    ¬ arc (X_c '' Set.Icc (0 : ℝ) u) A B n ↔ FinSep (X_c '' Set.Icc (0 : ℝ) u) A B n := by
  refine ⟨fun hnot => ?_, not_arc_of_finSep⟩
  by_contra hnosep
  apply hnot
  clear hnot
  induction n with
  | zero =>
    exact ⟨Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | succ n ih =>
    have hnosep_n : ¬ FinSep (X_c '' Set.Icc (0 : ℝ) u) A B n := by
      rintro ⟨F, hcard, hsep⟩
      exact hnosep ⟨F, Nat.lt_succ_of_lt hcard, hsep⟩
    rcases ih hnosep_n with ⟨γ0, hγ0, hdisj0⟩
    have htrim : ∀ i : Fin n, ∃ γ' : ℝ → ℂ, ContinuousOn γ' I_unit ∧ Set.InjOn γ' I_unit ∧
        γ' '' I_unit ⊆ γ0 i '' I_unit ∧ γ' 0 ∈ A ∧ γ' 1 ∈ B ∧
        ∀ t ∈ Set.Ioo (0 : ℝ) 1, γ' t ∉ A ∧ γ' t ∉ B :=
      fun i => trim_arc hA hB hAB (hγ0 i).1 (hγ0 i).2.1 (hγ0 i).2.2.2.1 (hγ0 i).2.2.2.2
    choose γ hγc hγinj hγsub hγA hγB hγint using htrim
    have hγS : ∀ i, Set.MapsTo (γ i) I_unit (X_c '' Set.Icc (0 : ℝ) u) := by
      intro i t ht
      rcases hγsub i ⟨t, ht, rfl⟩ with ⟨s, hs, hseq⟩
      rw [← hseq]; exact (hγ0 i).2.2.1 hs
    have hγdisj : ∀ i j, i ≠ j → Disjoint (γ i '' I_unit) (γ j '' I_unit) :=
      fun i j hij => (hdisj0 i j hij).mono (hγsub i) (hγsub j)
    set O := (X_c '' Set.Icc (0 : ℝ) u) \ (⋃ j : Fin n, γ j '' I_unit)
    by_cases hreach : ∃ W, ReachComp O A γ W ∧ (W ∩ B).Nonempty
    · rcases hreach with ⟨W, hWR, hWB⟩
      exact arc_succ_of_reachComp_inter_B hX hu hAB hγc hγinj hγS hγA hγB hγdisj hWR hWB
    · push Not at hreach
      have hnoB : ∀ W, ReachComp O A γ W → Disjoint W B := fun W hWR =>
        Set.disjoint_iff_inter_eq_empty.mpr (hreach W hWR)
      exact (hnosep (finSep_of_no_reachComp_inter_B hX hu hAB hγc hγinj hγS hγA hγB hγint hγdisj hnoB)).elim

/-! ### Part 4: `RClass_eq_RSep`, compactness, connectedness, and Frozen Class Lemma -/

private lemma finSepSet_anti {S A₁ A₂ B₁ B₂ : Set ℂ} {F : Finset ℂ}
    (hA : A₁ ⊆ A₂) (hB : B₁ ⊆ B₂) (h : FinSepSet S A₂ B₂ F) : FinSepSet S A₁ B₁ F := by
  rcases h with ⟨U, V, hU, hV, hUV, hcov, hAU, hBV⟩
  exact ⟨U, V, hU, hV, hUV, hcov,
    (Set.inter_subset_inter_left _ hA).trans hAU,
    (Set.inter_subset_inter_left _ hB).trans hBV⟩

private lemma finSep_anti {S A₁ A₂ B₁ B₂ : Set ℂ} {n : ℕ}
    (hA : A₁ ⊆ A₂) (hB : B₁ ⊆ B₂) (h : FinSep S A₂ B₂ n) : FinSep S A₁ B₁ n := by
  rcases h with ⟨F, hcard, hsep⟩
  exact ⟨F, hcard, finSepSet_anti hA hB hsep⟩

private lemma arc_mono {S₁ S₂ A₁ A₂ B₁ B₂ : Set ℂ} {n : ℕ}
    (hS : S₁ ⊆ S₂) (hA : A₁ ⊆ A₂) (hB : B₁ ⊆ B₂) (h : arc S₁ A₁ B₁ n) : arc S₂ A₂ B₂ n := by
  rcases h with ⟨γ, hγ, hdisj⟩
  exact ⟨γ, fun i => ⟨(hγ i).1, (hγ i).2.1, (hγ i).2.2.1.mono_right hS,
    hA (hγ i).2.2.2.1, hB (hγ i).2.2.2.2⟩, hdisj⟩

private lemma exists_pos_le_finset {ι : Type*} (I : Finset ι) (r : ι → ℝ)
    (hr : ∀ i ∈ I, 0 < r i) (r₀ : ℝ) (hr₀ : 0 < r₀) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ r₀ ∧ ∀ i ∈ I, δ ≤ r i := by
  induction I using Finset.cons_induction with
  | empty => exact ⟨r₀, hr₀, le_rfl, fun _ h => (Finset.notMem_empty _ h).elim⟩
  | cons a s has ih =>
    obtain ⟨δ, hδ, hδr₀, hδs⟩ := ih (fun i hi => hr i (Finset.mem_cons_of_mem hi))
    refine ⟨min δ (r a), lt_min hδ (hr a (Finset.mem_cons_self a s)),
      (min_le_left _ _).trans hδr₀, fun i hi => ?_⟩
    rcases Finset.mem_cons.mp hi with rfl | his
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (hδs i his)

/-- On any Peano continuum `S = X_c '' [0, u]`, `RClass S x = RSep S x`. -/
theorem RClass_eq_RSep
    {X_c : ℝ → ℂ} (hX : Continuous X_c) {u : ℝ} (hu : 0 ≤ u) (x : ℂ) :
    RClass (X_c '' Set.Icc (0 : ℝ) u) x = RSep (X_c '' Set.Icc (0 : ℝ) u) x := by
  refine Set.Subset.antisymm (RClass_subset_RSep _ _) ?_
  rintro y ⟨hx, hy, hxy⟩
  refine ⟨hx, hy, ?_⟩
  by_cases heq : x = y
  · exact Or.inl heq
  · right
    have hno_sep : ∀ r : ℝ, 0 < r → ∀ n : ℕ,
        ¬ FinSep (X_c '' Set.Icc (0 : ℝ) u) (Metric.ball x r) (Metric.ball y r) n :=
      hxy.resolve_left heq
    intro r hr n
    have hdpos : 0 < dist x y := dist_pos.mpr heq
    set r' : ℝ := min (r / 2) (dist x y / 4)
    have hr' : 0 < r' := lt_min (half_pos hr) (by linarith)
    have hdisj_cb : Disjoint (Metric.closedBall x r') (Metric.closedBall y r') := by
      rw [Set.disjoint_left]
      intro z hzx hzy
      rw [Metric.mem_closedBall] at hzx hzy
      have h1 : dist x y ≤ dist x z + dist z y := dist_triangle x z y
      rw [dist_comm x z] at h1
      have hr'd : r' ≤ dist x y / 4 := min_le_right _ _
      linarith
    have hno_cb : ¬ FinSep (X_c '' Set.Icc (0 : ℝ) u)
        (Metric.closedBall x r') (Metric.closedBall y r') n := fun hsep =>
      hno_sep r' hr' n (finSep_anti Metric.ball_subset_closedBall Metric.ball_subset_closedBall hsep)
    have harc_cb : arc (X_c '' Set.Icc (0 : ℝ) u)
        (Metric.closedBall x r') (Metric.closedBall y r') n := by
      by_contra hno_arc
      exact hno_cb ((peano_menger_closed hX hu Metric.isClosed_closedBall
        Metric.isClosed_closedBall hdisj_cb n).mp hno_arc)
    have hsubx : Metric.closedBall x r' ⊆ Metric.ball x r :=
      Metric.closedBall_subset_ball (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr))
    have hsuby : Metric.closedBall y r' ⊆ Metric.ball y r :=
      Metric.closedBall_subset_ball (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr))
    exact arc_mono Subset.rfl hsubx hsuby harc_cb

/-- `RClass (X_c '' [0, u]) x` is compact. -/
theorem isCompact_RClass
    {X_c : ℝ → ℂ} (hX : Continuous X_c) {u : ℝ} (hu : 0 ≤ u) (x : ℂ) :
    IsCompact (RClass (X_c '' Set.Icc (0 : ℝ) u) x) := by
  rw [RClass_eq_RSep hX hu x]
  set S := X_c '' Set.Icc (0 : ℝ) u
  have hScomp : IsCompact S := isCompact_Icc.image hX
  refine hScomp.of_isClosed_subset ?_ (fun _ hy => hy.2.1)
  rw [← isOpen_compl_iff, Metric.isOpen_iff]
  intro y hy
  by_cases hyS : y ∈ S
  · by_cases hxS : x ∈ S
    · simp only [Set.mem_compl_iff, RSep, Set.mem_ofPred_eq, not_and, not_or, not_forall,
        Classical.not_not] at hy
      rcases hy hxS hyS with ⟨hne, r, hr, n, hsep⟩
      have hdpos : 0 < dist x y := dist_pos.mpr hne
      set r' : ℝ := min (r / 2) (dist x y / 2)
      have hr' : 0 < r' := lt_min (half_pos hr) (half_pos hdpos)
      refine ⟨r', hr', fun z hzball hzR => ?_⟩
      rw [Metric.mem_ball] at hzball
      have hxz_ne : x ≠ z := by
        intro heq
        subst heq
        have : r' ≤ dist x y / 2 := min_le_right _ _
        linarith [dist_comm x y]
      have hno := hzR.2.2.resolve_left hxz_ne r' hr' n
      have hsubx : Metric.ball x r' ⊆ Metric.ball x r :=
        Metric.ball_subset_ball (le_trans (min_le_left _ _) (half_le_self hr.le))
      have hsubz : Metric.ball z r' ⊆ Metric.ball y r := by
        intro w hw
        rw [Metric.mem_ball] at hw ⊢
        have hr'r : r' ≤ r / 2 := min_le_left _ _
        calc dist w y ≤ dist w z + dist z y := dist_triangle w z y
          _ < r' + r' := add_lt_add hw hzball
          _ ≤ r := by linarith
      exact hno (finSep_anti hsubx hsubz hsep)
    · refine ⟨1, zero_lt_one, fun z _ hzR => hxS hzR.1⟩
  · obtain ⟨r, hr, hrsub⟩ := Metric.isOpen_iff.mp hScomp.isClosed.isOpen_compl y hyS
    exact ⟨r, hr, fun z hz hzR => hrsub hz hzR.2.1⟩

/-- `RClass (X_c '' [0, u]) x` is connected whenever `x ∈ X_c '' [0, u]`. -/
theorem isConnected_RClass
    {X_c : ℝ → ℂ} (hX : Continuous X_c) {u : ℝ} (hu : 0 ≤ u)
    {x : ℂ} (hx : x ∈ X_c '' Set.Icc (0 : ℝ) u) :
    IsConnected (RClass (X_c '' Set.Icc (0 : ℝ) u) x) := by
  set S := X_c '' Set.Icc (0 : ℝ) u
  have hScomp : IsCompact S := isCompact_Icc.image hX
  have hRcomp : IsCompact (RClass S x) := isCompact_RClass hX hu x
  have hReq : RClass S x = RSep S x := RClass_eq_RSep hX hu x
  refine ⟨⟨x, hx, hx, Or.inl rfl⟩, ?_⟩
  have hsplit : ∀ U V : Set ℂ, IsOpen U → IsOpen V →
      RClass S x ⊆ U ∪ V → x ∈ U → (RClass S x ∩ V).Nonempty →
      (RClass S x ∩ (U ∩ V)).Nonempty := by
    intro U V hU hV hcov hxU ⟨y, hyR, hyV⟩
    by_contra hno
    have hdisj_R : Disjoint (RClass S x ∩ U) (RClass S x ∩ V) := by
      rw [Set.disjoint_left]
      intro z hz1 hz2
      exact hno ⟨z, hz1.1, hz1.2, hz2.2⟩
    set C₁ : Set ℂ := RClass S x \ V
    set C₂ : Set ℂ := RClass S x \ U
    have hC₁_eq : C₁ = RClass S x ∩ U := by
      ext z
      constructor
      · rintro ⟨hzR, hznV⟩
        exact ⟨hzR, (hcov hzR).resolve_right hznV⟩
      · rintro ⟨hzR, hzU⟩
        exact ⟨hzR, fun hzV => Set.disjoint_left.mp hdisj_R ⟨hzR, hzU⟩ ⟨hzR, hzV⟩⟩
    have hC₂_eq : C₂ = RClass S x ∩ V := by
      ext z
      constructor
      · rintro ⟨hzR, hznU⟩
        exact ⟨hzR, (hcov hzR).resolve_left hznU⟩
      · rintro ⟨hzR, hzV⟩
        exact ⟨hzR, fun hzU => Set.disjoint_left.mp hdisj_R ⟨hzR, hzU⟩ ⟨hzR, hzV⟩⟩
    have hC₁_cl : IsClosed C₁ := (hRcomp.diff hV).isClosed
    have hC₂_cl : IsClosed C₂ := (hRcomp.diff hU).isClosed
    have hC₁₂_disj : Disjoint C₁ C₂ := by rw [hC₁_eq, hC₂_eq]; exact hdisj_R
    have hxC₁ : x ∈ C₁ := hC₁_eq.symm ▸ ⟨⟨hx, hx, Or.inl rfl⟩, hxU⟩
    have hyC₂ : y ∈ C₂ := hC₂_eq.symm ▸ ⟨hyR, hyV⟩
    have hxy_ne : x ≠ y := fun heq => Set.disjoint_left.mp hC₁₂_disj hxC₁ (heq ▸ hyC₂)
    obtain ⟨U', V', hU', hV', hUV', hC₁U', hC₂V'⟩ := exists_disjoint_open_of_sep
      (fun a ha => by
        obtain ⟨r, hr, hrsub⟩ := Metric.isOpen_iff.mp hC₂_cl.isOpen_compl a
          (Set.disjoint_left.mp hC₁₂_disj ha)
        exact ⟨r, hr, Set.disjoint_left.mpr fun w hw hw2 => hrsub hw hw2⟩)
      (fun b hb => by
        obtain ⟨r, hr, hrsub⟩ := Metric.isOpen_iff.mp hC₁_cl.isOpen_compl b
          (Set.disjoint_right.mp hC₁₂_disj hb)
        exact ⟨r, hr, Set.disjoint_left.mpr fun w hw hw1 => hrsub hw hw1⟩)
    set Kbd : Set ℂ := S \ (U' ∪ V')
    have hKbd_comp : IsCompact Kbd := hScomp.diff (hU'.union hV')
    have hKbd_notR : ∀ z : Kbd, z.1 ∉ RSep S x := by
      intro z hzR
      have hzR' : z.1 ∈ RClass S x := hReq.symm ▸ hzR
      rcases hcov hzR' with hzU | hzV
      · exact z.2.2 (Or.inl (hC₁U' (hC₁_eq.symm ▸ ⟨hzR', hzU⟩)))
      · exact z.2.2 (Or.inr (hC₂V' (hC₂_eq.symm ▸ ⟨hzR', hzV⟩)))
    have hex_sep : ∀ z : Kbd, ∃ r : ℝ, 0 < r ∧ ∃ F : Finset ℂ,
        ∃ Uz Vz : Set ℂ, IsOpen Uz ∧ IsOpen Vz ∧ Disjoint Uz Vz ∧
          S \ (F : Set ℂ) ⊆ Uz ∪ Vz ∧
          Metric.ball x r ∩ (S \ (F : Set ℂ)) ⊆ Uz ∧
          Metric.ball z.1 r ∩ (S \ (F : Set ℂ)) ⊆ Vz := by
      intro z
      have hnot := hKbd_notR z
      simp only [RSep, Set.mem_ofPred_eq, not_and, not_or, not_forall, Classical.not_not] at hnot
      rcases hnot hx z.2.1 with ⟨_, r, hr, _, F, _, Uz, Vz, hUz, hVz, hUVz, hcovz, hAz, hBz⟩
      exact ⟨r, hr, F, Uz, Vz, hUz, hVz, hUVz, hcovz, hAz, hBz⟩
    choose rz hrz_pos Fz Uz Vz hUz hVz hUVz hcovz hAz hBz using hex_sep
    obtain ⟨I, hIcov⟩ := hKbd_comp.elim_finite_subcover (fun z : Kbd => Metric.ball z.1 (rz z))
      (fun _ => Metric.isOpen_ball) (fun z hz => Set.mem_iUnion.mpr
        ⟨⟨z, hz⟩, Metric.mem_ball_self (hrz_pos ⟨z, hz⟩)⟩)
    obtain ⟨rx, hrx, hrx_sub⟩ := Metric.isOpen_iff.mp hU' x (hC₁U' hxC₁)
    obtain ⟨ry, hry, hry_sub⟩ := Metric.isOpen_iff.mp hV' y (hC₂V' hyC₂)
    obtain ⟨r₀, hr₀, hr₀_min, hr₀_I⟩ :=
      exists_pos_le_finset I rz (fun i _ => hrz_pos i) (min rx ry) (lt_min hrx hry)
    let F_tot : Finset ℂ := I.biUnion Fz
    let U_tot : Set ℂ := U' ∩ ⋂ i ∈ I, Uz i
    let V_tot : Set ℂ := V' ∪ ⋃ i ∈ I, Vz i
    have hUtot_open : IsOpen U_tot := hU'.inter (isOpen_biInter_finset fun i _ => hUz i)
    have hVtot_open : IsOpen V_tot := hV'.union (isOpen_biUnion fun i _ => hVz i)
    have hdisj_tot : Disjoint U_tot V_tot := by
      rw [Set.disjoint_left]
      rintro w ⟨hwU', hwUi⟩ (hwV' | hwVi)
      · exact Set.disjoint_left.mp hUV' hwU' hwV'
      · simp only [Set.mem_iUnion] at hwVi
        rcases hwVi with ⟨i, hiI, hwVi⟩
        have hwUi' : w ∈ Uz i := Set.mem_iInter.mp (Set.mem_iInter.mp hwUi i) hiI
        exact Set.disjoint_left.mp (hUVz i) hwUi' hwVi
    have hcov_tot : S \ (F_tot : Set ℂ) ⊆ U_tot ∪ V_tot := by
      intro w ⟨hwS, hwnF⟩
      by_cases hwV : ∃ i ∈ I, w ∈ Vz i
      · rcases hwV with ⟨i, hiI, hwi⟩
        exact Or.inr (Or.inr (Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨hiI, hwi⟩⟩))
      · push Not at hwV
        have hw_allU : ∀ i ∈ I, w ∈ Uz i := by
          intro i hiI
          have hwnFi : w ∉ (Fz i : Set ℂ) := fun hmem =>
            hwnF (Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨i, hiI, Finset.mem_coe.mp hmem⟩))
          exact (hcovz i ⟨hwS, hwnFi⟩).resolve_right (hwV i hiI)
        have hwnKbd : w ∉ Kbd := by
          intro hwK
          have hmem := hIcov hwK
          simp only [Set.mem_iUnion] at hmem
          rcases hmem with ⟨i, hiI, hwball⟩
          have hwnFi : w ∉ (Fz i : Set ℂ) := fun hmem =>
            hwnF (Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨i, hiI, Finset.mem_coe.mp hmem⟩))
          exact hwV i hiI (hBz i ⟨hwball, hwS, hwnFi⟩)
        have hwUV' : w ∈ U' ∪ V' := by
          by_contra hnot
          exact hwnKbd ⟨hwS, hnot⟩
        rcases hwUV' with hwU' | hwV'
        · exact Or.inl ⟨hwU', Set.mem_iInter.mpr fun i => Set.mem_iInter.mpr fun hiI => hw_allU i hiI⟩
        · exact Or.inr (Or.inl hwV')
    have hA_tot : Metric.ball x r₀ ∩ (S \ (F_tot : Set ℂ)) ⊆ U_tot := by
      intro w ⟨hwball, hwS, hwnF⟩
      refine ⟨hrx_sub (Metric.ball_subset_ball (hr₀_min.trans (min_le_left _ _)) hwball), ?_⟩
      refine Set.mem_iInter.mpr fun i => Set.mem_iInter.mpr fun hiI => ?_
      have hwnFi : w ∉ (Fz i : Set ℂ) := fun hmem =>
        hwnF (Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨i, hiI, Finset.mem_coe.mp hmem⟩))
      exact hAz i ⟨Metric.ball_subset_ball (hr₀_I i hiI) hwball, hwS, hwnFi⟩
    have hB_tot : Metric.ball y r₀ ∩ (S \ (F_tot : Set ℂ)) ⊆ V_tot := by
      intro w ⟨hwball, _, _⟩
      exact Or.inl (hry_sub (Metric.ball_subset_ball (hr₀_min.trans (min_le_right _ _)) hwball))
    have hsep_xy : FinSep S (Metric.ball x r₀) (Metric.ball y r₀) (F_tot.card + 1) :=
      ⟨F_tot, Nat.lt_succ_self _, U_tot, V_tot, hUtot_open, hVtot_open, hdisj_tot,
        hcov_tot, hA_tot, hB_tot⟩
    have hySep : y ∈ RSep S x := hReq ▸ hyR
    exact hySep.2.2.resolve_left hxy_ne r₀ hr₀ (F_tot.card + 1) hsep_xy
  intro U V hU hV hcov hneU hneV
  have hxR : x ∈ RClass S x := ⟨hx, hx, Or.inl rfl⟩
  rcases hcov hxR with hxU | hxV
  · exact hsplit U V hU hV hcov hxU hneV
  · rcases hsplit V U hV hU (Set.union_comm U V ▸ hcov) hxV hneU with ⟨z, hzR, hzV, hzU⟩
    exact ⟨z, hzR, hzU, hzV⟩

/-- Frozen Class Lemma: if `RClass (T f w) x` is disjoint from the suffix `X f '' [w, 1]`,
    then `RClass (T f 1) x = RClass (T f w) x`. -/
theorem frozen_class_eq
    (f : Ω) {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1) {x : ℂ} (hx : x ∈ T f w)
    (hdisj : Disjoint (RClass (T f w) x) (X f '' Set.Icc w 1)) :
    RClass (T f 1) x = RClass (T f w) x := by
  have hX : Continuous (X f) := continuous_X f
  set Sw : Set ℂ := T f w
  set S1 : Set ℂ := T f 1
  set Tail : Set ℂ := X f '' Set.Icc w 1
  have hSw_sub_S1 : Sw ⊆ S1 := Set.image_mono (Set.Icc_subset_Icc_right hw1)
  have hS1_eq : S1 = Sw ∪ Tail := by
    show X f '' Set.Icc (0 : ℝ) 1 = X f '' Set.Icc (0 : ℝ) w ∪ X f '' Set.Icc w 1
    rw [← Set.image_union, Set.Icc_union_Icc_eq_Icc hw0 hw1]
  have hSw_comp : IsCompact Sw := isCompact_Icc.image hX
  have hTail_comp : IsCompact Tail := isCompact_Icc.image hX
  have hSw_cl : IsClosed Sw := hSw_comp.isClosed
  have hTail_cl : IsClosed Tail := hTail_comp.isClosed
  -- Inclusion `RClass (T f w) x ⊆ RClass (T f 1) x`
  refine Set.Subset.antisymm ?_ ?_
  swap
  · rintro y ⟨hxw, hyw, hxy⟩
    exact ⟨hSw_sub_S1 hxw, hSw_sub_S1 hyw,
      hxy.imp id fun h r hr n => arc_mono hSw_sub_S1 Subset.rfl Subset.rfl (h r hr n)⟩
  -- Inclusion `RClass (T f 1) x ⊆ RClass (T f w) x`
  have hxR : x ∈ RClass Sw x := ⟨hx, hx, Or.inl rfl⟩
  have hxnotTail : x ∉ Tail := Set.disjoint_left.mp hdisj hxR
  obtain ⟨δx, hδx, hδx_sub⟩ := Metric.isOpen_iff.mp hTail_cl.isOpen_compl x hxnotTail
  set Ktail : Set ℂ := Sw ∩ Tail
  have hKtail_comp : IsCompact Ktail := hSw_comp.inter_right hTail_cl
  have hReq_w : RClass Sw x = RSep Sw x := RClass_eq_RSep hX hw0 x
  have hex_sep : ∀ z : Ktail, ∃ r : ℝ, 0 < r ∧ ∃ F : Finset ℂ,
      ∃ Uz Vz : Set ℂ, IsOpen Uz ∧ IsOpen Vz ∧ Disjoint Uz Vz ∧
        Sw \ (F : Set ℂ) ⊆ Uz ∪ Vz ∧
        Metric.ball x r ∩ (Sw \ (F : Set ℂ)) ⊆ Uz ∧
        Metric.ball z.1 r ∩ (Sw \ (F : Set ℂ)) ⊆ Vz := by
    intro z
    have hznotR : z.1 ∉ RSep Sw x := fun hzR =>
      Set.disjoint_left.mp hdisj (hReq_w.symm ▸ hzR) z.2.2
    simp only [RSep, Set.mem_ofPred_eq, not_and, not_or, not_forall, Classical.not_not] at hznotR
    rcases hznotR hx z.2.1 with ⟨_, r, hr, _, F, _, Uz, Vz, hUz, hVz, hUVz, hcovz, hAz, hBz⟩
    exact ⟨r, hr, F, Uz, Vz, hUz, hVz, hUVz, hcovz, hAz, hBz⟩
  choose rz hrz_pos Fz Uz Vz hUz hVz hUVz hcovz hAz hBz using hex_sep
  obtain ⟨I, hIcov⟩ := hKtail_comp.elim_finite_subcover (fun z : Ktail => Metric.ball z.1 (rz z))
    (fun _ => Metric.isOpen_ball) (fun z hz => Set.mem_iUnion.mpr
      ⟨⟨z, hz⟩, Metric.mem_ball_self (hrz_pos ⟨z, hz⟩)⟩)
  obtain ⟨rtail, hrtail, hrtail_δx, hrtail_I⟩ :=
    exists_pos_le_finset I rz (fun i _ => hrz_pos i) δx hδx
  let Ftail : Finset ℂ := I.biUnion Fz
  let Utail : Set ℂ := ⋂ i ∈ I, Uz i
  let Vtail : Set ℂ := ⋃ i ∈ I, Vz i
  have hUtail_open : IsOpen Utail := isOpen_biInter_finset fun i _ => hUz i
  have hVtail_open : IsOpen Vtail := isOpen_biUnion fun i _ => hVz i
  have hdisj_tail : Disjoint Utail Vtail := by
    rw [Set.disjoint_left]
    intro z hzU hzV
    simp only [Vtail, Set.mem_iUnion] at hzV
    rcases hzV with ⟨i, hiI, hzi⟩
    have hzu : z ∈ Uz i := Set.mem_iInter.mp (Set.mem_iInter.mp hzU i) hiI
    exact Set.disjoint_left.mp (hUVz i) hzu hzi
  have hSw_cov : Sw \ (Ftail : Set ℂ) ⊆ Utail ∪ Vtail := by
    intro z ⟨hzSw, hznF⟩
    by_cases hzV : ∃ i ∈ I, z ∈ Vz i
    · rcases hzV with ⟨i, hiI, hzi⟩
      exact Or.inr (Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨hiI, hzi⟩⟩)
    · push Not at hzV
      refine Or.inl (Set.mem_iInter.mpr fun i => Set.mem_iInter.mpr fun hiI => ?_)
      have hznFi : z ∉ (Fz i : Set ℂ) := fun hmem =>
        hznF (Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨i, hiI, Finset.mem_coe.mp hmem⟩))
      exact (hcovz i ⟨hzSw, hznFi⟩).resolve_right (hzV i hiI)
  have hKtail_V : Ktail \ (Ftail : Set ℂ) ⊆ Vtail := by
    intro z ⟨hzK, hznF⟩
    have hmem := hIcov hzK
    simp only [Set.mem_iUnion] at hmem
    rcases hmem with ⟨i, hiI, hzball⟩
    have hznFi : z ∉ (Fz i : Set ℂ) := fun hmem =>
      hznF (Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨i, hiI, Finset.mem_coe.mp hmem⟩))
    exact Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨hiI, hBz i ⟨hzball, hzK.1, hznFi⟩⟩⟩
  -- Lift `(A₀, B₀)` to disjoint open sets `(Ustar, Vstar)` in `ℂ` separating `ball x rtail` and `Tail` in `S1 \ Ftail`
  set A₀ : Set ℂ := Utail ∩ (Sw \ (Ftail : Set ℂ))
  set B₀ : Set ℂ := (Vtail ∩ (Sw \ (Ftail : Set ℂ))) ∪ (Tail \ (Ftail : Set ℂ))
  have hA₀_disj_B₀ : Disjoint A₀ B₀ := by
    rw [Set.disjoint_left]
    rintro z ⟨hzU, hzSw, hznF⟩ (⟨hzV, _, _⟩ | ⟨hzT, _⟩)
    · exact Set.disjoint_left.mp hdisj_tail hzU hzV
    · exact Set.disjoint_left.mp hdisj_tail hzU (hKtail_V ⟨⟨hzSw, hzT⟩, hznF⟩)
  have hA₀_open : ∀ z ∈ A₀, ∃ r : ℝ, 0 < r ∧ Disjoint (Metric.ball z r) B₀ := by
    intro z ⟨hzU, hzSw, hznF⟩
    have hznT : z ∉ Tail := fun hzT =>
      Set.disjoint_left.mp hdisj_tail hzU (hKtail_V ⟨⟨hzSw, hzT⟩, hznF⟩)
    have hopen : IsOpen (Utail ∩ Tailᶜ) := hUtail_open.inter hTail_cl.isOpen_compl
    obtain ⟨r, hr, hrsub⟩ := Metric.isOpen_iff.mp hopen z ⟨hzU, hznT⟩
    refine ⟨r, hr, Set.disjoint_left.mpr fun p hpball hpB => ?_⟩
    rcases hrsub hpball with ⟨hpU, hpnT⟩
    rcases hpB with ⟨hpV, _, _⟩ | ⟨hpT, _⟩
    · exact Set.disjoint_left.mp hdisj_tail hpU hpV
    · exact hpnT hpT
  have hB₀_open : ∀ z ∈ B₀, ∃ r : ℝ, 0 < r ∧ Disjoint (Metric.ball z r) A₀ := by
    intro z hzB
    have hopen : IsOpen (Vtail ∪ Swᶜ) := hVtail_open.union hSw_cl.isOpen_compl
    have hz_in : z ∈ Vtail ∪ Swᶜ := by
      rcases hzB with ⟨hzV, _, _⟩ | ⟨hzT, hznF⟩
      · exact Or.inl hzV
      · by_cases hzSw : z ∈ Sw
        · exact Or.inl (hKtail_V ⟨⟨hzSw, hzT⟩, hznF⟩)
        · exact Or.inr hzSw
    obtain ⟨r, hr, hrsub⟩ := Metric.isOpen_iff.mp hopen z hz_in
    refine ⟨r, hr, Set.disjoint_left.mpr fun p hpball ⟨hpU, hpSw, _⟩ => ?_⟩
    rcases hrsub hpball with hpV | hpnSw
    · exact Set.disjoint_left.mp hdisj_tail hpU hpV
    · exact hpnSw hpSw
  obtain ⟨Ustar, Vstar, hUstar, hVstar, hUVstar, hA₀U, hB₀V⟩ :=
    exists_disjoint_open_of_sep hA₀_open hB₀_open
  have hS1_cov_star : S1 \ (Ftail : Set ℂ) ⊆ Ustar ∪ Vstar := by
    intro z ⟨hzS1, hznF⟩
    rw [hS1_eq] at hzS1
    rcases hzS1 with hzSw | hzT
    · rcases hSw_cov ⟨hzSw, hznF⟩ with hzU | hzV
      · exact Or.inl (hA₀U ⟨hzU, hzSw, hznF⟩)
      · exact Or.inr (hB₀V (Or.inl ⟨hzV, hzSw, hznF⟩))
    · exact Or.inr (hB₀V (Or.inr ⟨hzT, hznF⟩))
  have hx_star : Metric.ball x rtail ∩ (S1 \ (Ftail : Set ℂ)) ⊆ Ustar := by
    intro z ⟨hzball, hzS1, hznF⟩
    have hznT : z ∉ Tail := hδx_sub (Metric.ball_subset_ball hrtail_δx hzball)
    have hzSw : z ∈ Sw := (hS1_eq ▸ hzS1).resolve_right hznT
    refine hA₀U ⟨?_, hzSw, hznF⟩
    refine Set.mem_iInter.mpr fun i => Set.mem_iInter.mpr fun hiI => ?_
    have hznFi : z ∉ (Fz i : Set ℂ) := fun hmem =>
      hznF (Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨i, hiI, Finset.mem_coe.mp hmem⟩))
    exact hAz i ⟨Metric.ball_subset_ball (hrtail_I i hiI) hzball, hzSw, hznFi⟩
  -- Now prove every `y ∈ RClass S1 x` lies in `RClass Sw x`
  intro y hyR1
  by_contra hynRw
  have hySep1 : y ∈ RSep S1 x := RClass_subset_RSep S1 x hyR1
  have hxy_ne : x ≠ y := fun heq => hynRw (heq ▸ hxR)
  by_cases hySw : y ∈ Sw
  · have hynSepw : y ∉ RSep Sw x := fun h => hynRw (hReq_w.symm ▸ h)
    simp only [RSep, Set.mem_ofPred_eq, not_and, not_or, not_forall, Classical.not_not] at hynSepw
    rcases hynSepw hx hySw with ⟨_, ry, hry, _, Fy, _, Uy, Vy, hUy, hVy, hUVy, hcovy, hAy, hBy⟩
    set r' : ℝ := min rtail ry
    have hr' : 0 < r' := lt_min hrtail hry
    let Fcomb : Finset ℂ := Fy ∪ Ftail
    let Ucomb : Set ℂ := Uy ∩ Ustar
    let Vcomb : Set ℂ := Vy ∪ Vstar
    have hsep_comb : FinSep S1 (Metric.ball x r') (Metric.ball y r') (Fcomb.card + 1) := by
      refine ⟨Fcomb, Nat.lt_succ_self _, Ucomb, Vcomb, hUy.inter hUstar, hVy.union hVstar, ?_, ?_, ?_, ?_⟩
      · rw [Set.disjoint_left]
        rintro z ⟨hzUy, hzUs⟩ (hzVy | hzVs)
        · exact Set.disjoint_left.mp hUVy hzUy hzVy
        · exact Set.disjoint_left.mp hUVstar hzUs hzVs
      · intro z ⟨hzS1, hznFc⟩
        have hznFy : z ∉ (Fy : Set ℂ) := fun h =>
          hznFc (Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_coe.mp h)))
        have hznFt : z ∉ (Ftail : Set ℂ) := fun h =>
          hznFc (Finset.mem_coe.mpr (Finset.mem_union_right _ (Finset.mem_coe.mp h)))
        rcases hS1_cov_star ⟨hzS1, hznFt⟩ with hzUs | hzVs
        · have hzSw : z ∈ Sw := by
            by_contra hznSw
            have hzT : z ∈ Tail := (hS1_eq ▸ hzS1).resolve_left hznSw
            exact Set.disjoint_left.mp hUVstar hzUs (hB₀V (Or.inr ⟨hzT, hznFt⟩))
          rcases hcovy ⟨hzSw, hznFy⟩ with hzUy | hzVy
          · exact Or.inl ⟨hzUy, hzUs⟩
          · exact Or.inr (Or.inl hzVy)
        · exact Or.inr (Or.inr hzVs)
      · intro z ⟨hzball, hzS1, hznFc⟩
        have hznFy : z ∉ (Fy : Set ℂ) := fun h =>
          hznFc (Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_coe.mp h)))
        have hznFt : z ∉ (Ftail : Set ℂ) := fun h =>
          hznFc (Finset.mem_coe.mpr (Finset.mem_union_right _ (Finset.mem_coe.mp h)))
        have hzUs : z ∈ Ustar :=
          hx_star ⟨Metric.ball_subset_ball (min_le_left _ _) hzball, hzS1, hznFt⟩
        have hznT : z ∉ Tail := hδx_sub (Metric.ball_subset_ball ((min_le_left _ _).trans hrtail_δx) hzball)
        have hzSw : z ∈ Sw := (hS1_eq ▸ hzS1).resolve_right hznT
        exact ⟨hAy ⟨Metric.ball_subset_ball (min_le_right _ _) hzball, hzSw, hznFy⟩, hzUs⟩
      · intro z ⟨hzball, hzS1, hznFc⟩
        have hznFy : z ∉ (Fy : Set ℂ) := fun h =>
          hznFc (Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_coe.mp h)))
        have hznFt : z ∉ (Ftail : Set ℂ) := fun h =>
          hznFc (Finset.mem_coe.mpr (Finset.mem_union_right _ (Finset.mem_coe.mp h)))
        by_cases hzSw : z ∈ Sw
        · exact Or.inl (hBy ⟨Metric.ball_subset_ball (min_le_right _ _) hzball, hzSw, hznFy⟩)
        · have hzT : z ∈ Tail := (hS1_eq ▸ hzS1).resolve_left hzSw
          exact Or.inr (hB₀V (Or.inr ⟨hzT, hznFt⟩))
    exact hySep1.2.2.resolve_left hxy_ne r' hr' (Fcomb.card + 1) hsep_comb
  · obtain ⟨ε, hε, hεsub⟩ := Metric.isOpen_iff.mp hSw_cl.isOpen_compl y hySw
    set r' : ℝ := min rtail ε
    have hr' : 0 < r' := lt_min hrtail hε
    have hsep_y : FinSep S1 (Metric.ball x r') (Metric.ball y r') (Ftail.card + 1) := by
      refine ⟨Ftail, Nat.lt_succ_self _, Ustar, Vstar, hUstar, hVstar, hUVstar, hS1_cov_star, ?_, ?_⟩
      · intro z ⟨hzball, hzSF⟩
        exact hx_star ⟨Metric.ball_subset_ball (min_le_left _ _) hzball, hzSF⟩
      · intro z ⟨hzball, hzS1, hznFt⟩
        have hznSw : z ∉ Sw := hεsub (Metric.ball_subset_ball (min_le_right _ _) hzball)
        have hzT : z ∈ Tail := (hS1_eq ▸ hzS1).resolve_left hznSw
        exact hB₀V (Or.inr ⟨hzT, hznFt⟩)
    exact hySep1.2.2.resolve_left hxy_ne r' hr' (Ftail.card + 1) hsep_y

end

end Conjectures.BrownianBuriedPoints.FrozenTargets
