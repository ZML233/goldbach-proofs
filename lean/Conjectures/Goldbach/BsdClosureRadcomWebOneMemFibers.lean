import Mathlib

open Finset Polynomial

theorem Conjectures.Goldbach.BsdClosureRadcomWebOneMemFibers : (by classical exact ∀ {A V : Type*} [CommRing A] [AddCommGroup V] [Module A V] [Module.Finite A V], ∀ (H : Submodule A (Module.End A V)), (∀ x ∈ H, ∀ y ∈ H, x * y ∈ H) → (∀ m : Ideal A, m.IsMaximal → ∃ k ∈ H, LinearMap.range (1 - k) ≤ m • (⊤ : Submodule A V)) → (1 : Module.End A V) ∈ H) := by
  classical
  intro A V _ _ _ _ H hmul hlocal
  by_contra hno
  let I : Ideal A := H.comap ((LinearMap.id : A →ₗ[A] A).smulRight (1 : Module.End A V))
  have hI : I ≠ ⊤ := by
    intro he
    have h1 : (1:A) ∈ I := he.symm ▸ Submodule.mem_top
    change (1:A) • (1 : Module.End A V) ∈ H at h1
    exact hno (by simpa using h1)
  obtain ⟨m, hm, him⟩ := Ideal.exists_le_maximal I hI
  obtain ⟨k, hk, hr⟩ := hlocal m hm
  obtain ⟨p, hp, _, hcoeff, heval⟩ :=
    LinearMap.exists_monic_and_natDegree_eq_and_coeff_mem_pow_and_aeval_eq_zero A (1-k) m hr
  have hpow (i : ℕ) : 1 - (1-k)^i ∈ H := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [show 1 - (1-k)^(i+1) = (1 - (1-k)^i) + k - (1 - (1-k)^i)*k by
        rw [pow_succ]
        noncomm_ring]
      exact H.sub_mem (H.add_mem ih hk) (hmul _ ih _ hk)
  have hv : p.eval 1 ∈ I := by
    change p.eval 1 • (1 : Module.End A V) ∈ H
    rw [← sub_zero (p.eval 1 • (1 : Module.End A V)), ← heval,
      eval_eq_sum_range, aeval_eq_sum_range, Finset.sum_smul, ← Finset.sum_sub_distrib]
    refine H.sum_mem (fun i _ => ?_)
    rw [one_pow, mul_one, ← smul_sub]
    exact H.smul_mem _ (hpow i)
  have hrest : (∑ i ∈ range p.natDegree, p.coeff i) ∈ m := by
    refine m.sum_mem (fun i hi => ?_)
    exact Ideal.pow_le_self (Nat.sub_ne_zero_of_lt (mem_range.mp hi)) (hcoeff i)
  have hmem := him hv
  rw [eval_eq_sum_range, sum_range_succ] at hmem
  simp only [one_pow, mul_one, hp.coeff_natDegree] at hmem
  exact hm.isPrime.one_notMem (by simpa using m.sub_mem hmem hrest)
