import Mathlib

open Filter

theorem Conjectures.Bsd.ClosureW9RankconeFactor : (by classical exact ∀ {ι : Type*} {l : Filter ι} [l.NeBot] {L : ι → Type*} [∀ i, Lattice (L i)] [∀ i, BoundedOrder (L i)] {M N : Type*} [CompleteLattice M] [CompleteLattice N] [MetricSpace M] [MetricSpace N] {r : ι → ℝ} (lenL : ∀ i, L i → ℝ) (dL : ∀ i, L i → L i → ℝ) (lenM : M → ℝ) (lenN : N → ℝ) (limM : (∀ i, L i) → M) (limN : (∀ i, L i) → N), (∀ x y, limM (fun i => x i ⊓ y i) = limM x ⊓ limM y) → (∀ x y, limM (fun i => x i ⊔ y i) = limM x ⊔ limM y) → limM (fun _ => ⊥) = ⊥ → limM (fun _ => ⊤) = ⊤ → (∀ x y, limN (fun i => x i ⊓ y i) = limN x ⊓ limN y) → (∀ x y, limN (fun i => x i ⊔ y i) = limN x ⊔ limN y) → limN (fun _ => ⊥) = ⊥ → limN (fun _ => ⊤) = ⊤ → (∀ x, Filter.Tendsto (fun i => r i * lenL i (x i)) l (nhds (lenM (limM x)))) → (∀ x, Filter.Tendsto (fun i => r i * lenL i (x i)) l (nhds (lenN (limN x)))) → (∀ x y, Filter.Tendsto (fun i => r i * dL i (x i) (y i)) l (nhds (dist (limM x) (limM y)))) → (∀ x y, Filter.Tendsto (fun i => r i * dL i (x i) (y i)) l (nhds (dist (limN x) (limN y)))) → (∀ x y, limM x = limM y ↔ Filter.Tendsto (fun i => r i * dL i (x i) (y i)) l (nhds 0)) → (∀ x y, limN x = limN y ↔ Filter.Tendsto (fun i => r i * dL i (x i) (y i)) l (nhds 0)) → Function.Surjective limM → ∃ f : BoundedLatticeHom M N, (∀ x, f (limM x) = limN x) ∧ (∀ x, lenN (f x) = lenM x) ∧ Isometry f) := by

  classical
  intro ι l _ L _ _ M N _ _ _ _ r lenL dL lenM lenN p q pi ps pb pt qi qs qb qt lm ln dm dn em en hp
  let s := Function.surjInv hp
  have hs : ∀ x, p (s x) = x := Function.surjInv_eq hp
  let g := fun x => q (s x)
  have hg (x) : g (p x) = q x := (en _ _).mpr ((em _ _).mp (hs (p x)))
  let f : BoundedLatticeHom M N := {
    toFun := g
    map_sup' := by
      intro a b
      obtain ⟨x, rfl⟩ := hp a
      obtain ⟨y, rfl⟩ := hp b
      rw [← ps, hg, hg, hg, qs]
    map_inf' := by
      intro a b
      obtain ⟨x, rfl⟩ := hp a
      obtain ⟨y, rfl⟩ := hp b
      rw [← pi, hg, hg, hg, qi]
    map_top' := by rw [← pt, hg, qt]
    map_bot' := by rw [← pb, hg, qb] }
  refine ⟨f, hg, ?_, ?_⟩
  · intro x
    obtain ⟨a, rfl⟩ := hp x
    change lenN (g (p a)) = _
    rw [hg]
    exact tendsto_nhds_unique (ln a) (lm a)
  · apply Isometry.of_dist_eq
    intro x y
    obtain ⟨a, rfl⟩ := hp x
    obtain ⟨b, rfl⟩ := hp y
    change dist (g (p a)) (g (p b)) = _
    rw [hg, hg]
    exact tendsto_nhds_unique (dn a b) (dm a b)
