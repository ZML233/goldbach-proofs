import Mathlib.Topology.Sequences
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Compact

theorem Lex20.max : (by classical exact ∀ {A : Set (ℕ → ℝ)}, IsCompact A → A.Nonempty → ∃ x ∈ A, ∀ (n : ℕ), ∀ y ∈ A, (∀ k < n, y k = x k) → y n ≤ x n) := by

  intro A ha hn
  let S : ℕ → Set (ℕ → ℝ) := Nat.rec A fun n s => {x ∈ s | ∀ y ∈ s, y n ≤ x n}
  have ds (n : ℕ) : S (n+1) ⊆ S n := fun _ h => h.1
  have cc (n : ℕ) : IsCompact (S n) ∧ (S n).Nonempty := by
    induction n with
    | zero => exact ⟨ha,hn⟩
    | succ n ih =>
      obtain ⟨x,hx,hm⟩ := ih.1.exists_isMaxOn ih.2 (continuous_apply n).continuousOn
      refine ⟨?_,x,hx,fun y hy => hm hy⟩
      have e : S (n+1) = S n ∩ {y | x n ≤ y n} := by
        ext z
        constructor
        · intro h
          exact ⟨h.1,h.2 x hx⟩
        · intro h
          exact ⟨h.1,fun y hy => le_trans (hm hy) h.2⟩
      rw [e]
      exact ih.1.inter_right (isClosed_le continuous_const (continuous_apply n))
  obtain ⟨x,hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed S ds
    (fun n => (cc n).2) ha (fun n => (cc n).1.isClosed)
  have h := Set.mem_iInter.mp hx
  refine ⟨x,h 0,?_⟩
  intro n y hy he
  apply (h (n+1)).2 y
  induction n with
  | zero => exact hy
  | succ n ih =>
    exact ⟨ih (fun k hk => he k (by omega)),fun z hz =>
      ((h (n+1)).2 z hz).trans_eq (he n (by omega)).symm⟩


theorem Conjectures.Bsd.ClosureTensorOptimize : (by classical exact ∀ {M : Type*} {A : Set M}, A.Nonempty → ∀ (score : M → ℕ → ℝ), (∀ (u : ℕ → M), (∀ k, u k ∈ A) → ∃ x ∈ A, ∀ (n : ℕ), Filter.Tendsto (fun k => score (u k) n) (Filter.hyperfilter ℕ) (nhds (score x n))) → ∃ x ∈ A, ∀ (n : ℕ), ∀ y ∈ A, (∀ k < n, score y k = score x k) → score y n ≤ score x n) := by

  intro M A ha score h
  have hc : IsCompact (score '' A) := by
    apply IsSeqCompact.isCompact
    intro v hv
    choose u hu he using hv
    obtain ⟨x,hx,hh⟩ := h u hu
    have ht : Filter.Tendsto v (Filter.hyperfilter ℕ) (nhds (score x)) := by
      rw [show v = fun k => score (u k) from (funext he).symm]
      exact tendsto_pi_nhds.mpr hh
    have hp : MapClusterPt (score x) Filter.atTop v :=
      Filter.NeBot.mono (by infer_instance : (Filter.map v (Filter.hyperfilter ℕ)).NeBot) (le_inf ht (Filter.map_mono Nat.hyperfilter_le_atTop))
    exact ⟨_,⟨x,hx,rfl⟩,hp.tendsto_subseq⟩
  obtain ⟨_,⟨x,hx,rfl⟩,hh⟩ := Lex20.max hc (ha.image score)
  exact ⟨x,hx,fun n y hy he => hh n _ ⟨y,hy,rfl⟩ he⟩
