import Mathlib

theorem Conjectures.Goldbach.ExplorepGOrbitRecurrence : (by
  classical
  exact ∀ N : ℕ, 16 ≤ N → Even N →
    let V := (Finset.range (N + 1)).filter (fun p => Nat.Prime p ∧ p ^ 2 ≤ N ∧ ¬ p ∣ N)
    let f := fun p : ℕ => Nat.minFac (N - p)
    V.Nonempty → (¬ (∃ a b : ℕ, Nat.Prime a ∧ Nat.Prime b ∧ a + b = N)) → ∀ p ∈ V, ∃ i j : ℕ, i + 2 ≤ j ∧ j ≤ V.card ∧ (f^[i]) p = (f^[j]) p ∧ Set.InjOn (fun k : ℕ => (f^[k]) p) (Set.Iio j)) := by
  intro N hN _ V f _ hno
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
  intro p hp
  classical
  let a := fun i : ℕ => f^[i] p
  have step (i : ℕ) : a (i+1) = f (a i) := Function.iterate_succ_apply' _ _ _
  have stays (i : ℕ) : a i ∈ V := by
    induction i with
    | zero => exact hp
    | succ i ih => rw [step]; exact (transition _ ih).1
  have occurs : ∃ j : ℕ, j ≤ V.card ∧ ∃ i < j, a i = a j := by
    have sh : V.card < (Finset.range (V.card + 1)).card := by simp
    obtain ⟨x,hx,y,hy,hne,he⟩ :=
      Finset.exists_ne_map_eq_of_card_lt_of_maps_to (f := a) sh (fun i _ => stays i)
    rcases hne.lt_or_gt with h|h
    · exact ⟨y,Nat.le_of_lt_succ (Finset.mem_range.mp hy),x,h,he⟩
    · exact ⟨x,Nat.le_of_lt_succ (Finset.mem_range.mp hx),y,h,he.symm⟩
  obtain ⟨hj,i,hi,e⟩ := Nat.find_spec occurs
  refine ⟨i,Nat.find occurs,?_,hj,e,?_⟩
  · have hn : i + 1 ≠ Nat.find occurs := by
      intro h
      rw [← h,step] at e
      exact (transition _ (stays i)).2 e.symm
    omega
  · intro x hx y hy heq
    change x < Nat.find occurs at hx
    change y < Nat.find occurs at hy
    rcases lt_trichotomy x y with h|h|h
    · exact (Nat.find_min occurs hy ⟨hy.le.trans hj,x,h,heq⟩).elim
    · exact h
    · exact (Nat.find_min occurs hx ⟨hx.le.trans hj,y,h,heq.symm⟩).elim
