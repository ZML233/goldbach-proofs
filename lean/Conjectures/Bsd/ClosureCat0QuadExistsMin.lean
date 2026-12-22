import Mathlib

open scoped Topology

theorem Conjectures.Bsd.ClosureCat0QuadExistsMin : (by classical exact ∀ {X : Type*} [MetricSpace X] {seg : X → X → Set.Icc (0 : ℝ) 1 → X} {s : Set X} {f : X → ℝ}, (∀ (a b : X) (t : Set.Icc (0 : ℝ) 1), ∃ c : X, ∀ z : X, dist z c ^ 2 ≤ (1 - (t : ℝ)) * dist z a ^ 2 + (t : ℝ) * dist z b ^ 2 - (1 - (t : ℝ)) * (t : ℝ) * dist a b ^ 2) → (∀ a ∈ s, ∀ b ∈ s, ∀ t : Set.Icc (0 : ℝ) 1, f (seg a b t) ≤ (1 - (t : ℝ)) * f a + (t : ℝ) * f b - (1 - (t : ℝ)) * (t : ℝ) * dist a b ^ 2) → (∀ a ∈ s, ∀ b ∈ s, ∀ t : Set.Icc (0 : ℝ) 1, seg a b t ∈ s) → IsComplete s → s.Nonempty → BddBelow (f '' s) → (∀ r : ℝ, IsClosed {x ∈ s | f x ≤ r}) → ∃ a ∈ s, IsMinOn f s a) := by
  classical
  intro X _ seg s f _ hquad hconv hcomp hne hbdd hclosed
  let l : ℝ := sInf (f '' s)
  have hl : ∀ y ∈ s, l ≤ f y := fun y hy => csInf_le hbdd ⟨y, hy, rfl⟩
  obtain ⟨r, _, hr_lim, hr_mem⟩ := exists_seq_tendsto_sInf (hne.image f) hbdd
  have hxs : ∀ n, (hr_mem n).choose ∈ s := fun n => (hr_mem n).choose_spec.1
  have hfx : ∀ n, f ((hr_mem n).choose) = r n := fun n => (hr_mem n).choose_spec.2
  let x : ℕ → X := fun n => (hr_mem n).choose
  have hxlim : Filter.Tendsto (fun n => f (x n)) Filter.atTop (nhds l) := by
    have heq : (fun n => f (x n)) = r := funext hfx
    rw [heq]
    exact hr_lim
  have hcauchy : CauchySeq x := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hlt : l < l + ε ^ 2 / 4 := lt_add_of_pos_right l (by positivity)
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hxlim.eventually (gt_mem_nhds hlt))
    refine ⟨N, fun m hm n hn => ?_⟩
    let half : Set.Icc (0 : ℝ) 1 := ⟨1 / 2, by norm_num⟩
    have hmid_mem : seg (x m) (x n) half ∈ s := hconv (x m) (hxs m) (x n) (hxs n) half
    have h1 : l ≤ f (seg (x m) (x n) half) := hl _ hmid_mem
    have h2 := hquad (x m) (hxs m) (x n) (hxs n) half
    have hm' := hN m hm
    have hn' := hN n hn
    have hsq : dist (x m) (x n) ^ 2 < ε ^ 2 := by
      have : (half : ℝ) = 1 / 2 := rfl
      rw [this] at h2
      linarith
    exact lt_of_pow_lt_pow_left₀ 2 hε.le hsq
  obtain ⟨a, has, hxa⟩ := cauchySeq_tendsto_of_isComplete hcomp hxs hcauchy
  have hfa_le : f a ≤ l := by
    apply le_of_forall_gt_imp_ge_of_dense
    intro b hbl
    have hev : ∀ᶠ n in Filter.atTop, x n ∈ {y ∈ s | f y ≤ b} :=
      (hxlim.eventually (ge_mem_nhds hbl)).mono fun n hn => ⟨hxs n, hn⟩
    exact ((hclosed b).mem_of_tendsto hxa hev).2
  exact ⟨a, has, isMinOn_iff.mpr fun y hy => le_trans hfa_le (hl y hy)⟩
