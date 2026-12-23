import Mathlib

theorem Conjectures.Goldbach.ExplorepGCycleCore : (by
  classical
  exact ∀ N : ℕ, 16 ≤ N → Even N →
    let V := (Finset.range (N + 1)).filter (fun p => Nat.Prime p ∧ p ^ 2 ≤ N ∧ ¬ p ∣ N)
    let f := fun p : ℕ => Nat.minFac (N - p)
    V.Nonempty → (¬ (∃ a b : ℕ, Nat.Prime a ∧ Nat.Prime b ∧ a + b = N)) → ∃ S : Finset ℕ, S ⊆ V ∧ 2 ≤ S.card ∧ S.image f = S ∧ (∀ T : Finset ℕ, T ⊆ S → T.Nonempty → T.image f ⊆ T → T = S)) := by
  intro N hN _ V f hV hno
  have transition : ∀ p ∈ V, f p ∈ V ∧ f p ≠ p := by
    intro p hp
    obtain ⟨_,hpr,hp2,hnd⟩ := Finset.mem_filter.mp hp
    have hhalf : 2 * p ≤ N := by nlinarith [hpr.two_le]
    have hpn : p ≤ N := by omega
    have hq : 2 ≤ N - p := by omega
    have hfp : Nat.Prime (f p) := Nat.minFac_prime (by omega)
    have hfd : f p ∣ N - p := Nat.minFac_dvd _
    have hfne : f p ≠ p := by
      intro e
      rw [e] at hfd
      exact hnd (by simpa only [Nat.sub_add_cancel hpn] using Nat.dvd_add hfd (dvd_refl p))
    have hfn : ¬ f p ∣ N := by
      intro h
      apply hfne
      apply (Nat.prime_dvd_prime_iff_eq hfp hpr).mp
      simpa only [Nat.sub_sub_self hpn] using Nat.dvd_sub h hfd
    have hcomp : ¬ Nat.Prime (N - p) :=
      fun h => hno ⟨p,N-p,hpr,h,Nat.add_sub_of_le hpn⟩
    have hb : f p ^ 2 ≤ N := (Nat.minFac_sq_le_self (by omega) hcomp).trans (Nat.sub_le N p)
    exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by nlinarith [hfp.two_le]),
      hfp,hb,hfn⟩,hfne⟩
  classical
  let C := V.powerset.filter fun S => S.Nonempty ∧ S.image f ⊆ S
  have hC : V ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (by rfl),
    hV,Finset.image_subset_iff.mpr (fun p hp => (transition p hp).1)⟩
  obtain ⟨S,hS,hmin⟩ := C.exists_min_image Finset.card ⟨V,hC⟩
  obtain ⟨hSV,hne,hmap⟩ := Finset.mem_filter.mp hS
  have hsub := Finset.mem_powerset.mp hSV
  have core : ∀ T : Finset ℕ, T ⊆ S → T.Nonempty → T.image f ⊆ T → T = S := by
    intro T hT ht him
    exact Finset.eq_of_subset_of_card_le hT (hmin T (Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (hT.trans hsub),ht,him⟩))
  refine ⟨S,hsub,?_,core _ hmap (hne.image f) (Finset.image_mono f hmap),core⟩
  obtain ⟨p,hp⟩ := hne
  by_contra! hle
  exact (transition p (hsub hp)).2 ((Finset.card_le_one.mp (by omega : S.card ≤ 1))
    _ (hmap (Finset.mem_image_of_mem _ hp)) _ hp)
