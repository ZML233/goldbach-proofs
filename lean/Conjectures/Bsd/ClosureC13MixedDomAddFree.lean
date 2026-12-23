import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC10C13i

theorem Conjectures.Bsd.ClosureC13MixedDomAddFree : (∀ {m u : Finset ℕ} {T A B : Conjectures.Bsd.SeedC03.HMat ℕ}
    (ha : A ∈ Conjectures.Bsd.SeedC10C13.C13.mixedDom m u T)
    (h : Disjoint m u) (hb : B.Width u), A + B ∈ Conjectures.Bsd.SeedC10C13.C13.mixedDom m u T) := by
  intro m u T A B ha h hb
  have split (i j : ℕ) (nz : (A+B).mat i j ≠ 0) : A.mat i j ≠ 0 ∨ B.mat i j ≠ 0 := by
    by_contra! hn
    exact nz (by simp [hn.1, hn.2])
  refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_⟩
  · intro i j nz
    exact (split i j nz).elim (fun hi => ha.1.allowed.1 hi) (fun hi => hb.allowed.1 hi)
  · intro i j
    exact add_mem (ha.1.allowed.2 i j) (hb.allowed.2 i j)
  · intro i j nz
    exact (split i j nz).elim (fun hi => ha.1.on.1 hi) (fun hi => Finset.mem_union_right m (hb.on.1 hi))
  · intro i j nz
    exact (split i j nz).elim (fun hi => ha.1.on.2 hi) (fun hi => Finset.mem_union_right m (hb.on.2 hi))
  · intro x hr hn
    have hp := ha.2 hr hn

    have hz : B.mat * x = 0 := by
      apply Conjectures.Bsd.SeedC03.QMat.ext
      intro i j
      rw [Conjectures.Bsd.SeedC03.QMat.mul_apply_of_cols hb.on.2]
      rw [Conjectures.Bsd.SeedC03.QMat.zero_apply]
      apply Finset.sum_eq_zero
      intro k hk
      have he : x k j = 0 := by
        by_contra hnz
        exact Finset.disjoint_left.mp h (hr hnz) hk
      rw [he, mul_zero]
    have hh : B.quad x = 0 := by
      unfold Conjectures.Bsd.SeedC03.HMat.quad
      rw [Conjectures.Bsd.SeedC03.QMat.mul_assoc, hz]
      simp
    simpa only [Conjectures.Bsd.SeedC03.HMat.sub_quad,
      Conjectures.Bsd.SeedC03.HMat.add_quad, hh, add_zero] using hp
