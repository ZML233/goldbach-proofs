import Mathlib

theorem Conjectures.Bsd.ClosureTransport : (by classical exact ∀ {R A ι : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A] (V : ι → Submodule R A), (∀ a : ι, (1 : A) ∈ V a) → (∀ a c : ι, ∃ b : ι, ∃ u : A, IsUnit u ∧ ∀ x ∈ V a * V b, u * x ∈ V c ^ 2) → ∀ (a c : ι) (n : ℕ), ∃ u : A, IsUnit u ∧ ∀ x ∈ V a ^ n, u * x ∈ V c ^ (n + 2)) := by
  intro R A ι _ _ _ V ho step a c n
  let D (P Q : Submodule R A) := ∃ u : A, IsUnit u ∧ ∀ x ∈ P, u*x ∈ Q
  have refl (P) : D P P := ⟨1,isUnit_one,fun x hx => by rwa [one_mul]⟩
  have trans {P Q S} (h : D P Q) (k : D Q S) : D P S := by
    obtain ⟨u,hu,fu⟩ := h
    obtain ⟨v,hv,fv⟩ := k
    exact ⟨v*u,hv.mul hu,fun x hx => by rw [mul_assoc]; exact fv _ (fu _ hx)⟩
  have mul {P Q T U} (h : D P Q) (k : D T U) : D (P*T) (Q*U) := by
    obtain ⟨u,hu,fu⟩ := h
    obtain ⟨v,hv,fv⟩ := k
    refine ⟨u*v,hu.mul hv,fun x hx => ?_⟩
    refine Submodule.mul_induction_on hx (fun y hy z hz => ?_) (fun y z hy hz => ?_)
    ·
      rw [mul_mul_mul_comm]
      exact Submodule.mul_mem_mul (fu _ hy) (fv _ hz)
    ·
      rw [mul_add]
      exact (Q*U).add_mem hy hz
  have power {P Q} (h : D P Q) (m : ℕ) : D (P^m) (Q^m) := by
    induction m with
    | zero => simp only [pow_zero]; exact refl _
    | succ m ih => rw [pow_succ,pow_succ]; exact mul ih h
  have dyadic (d : ℕ) (z : ι) (s t : ℕ) (he : s+t+1 = 2^d) :
      D (V a ^ s * V c ^ t) (V z ^ (2^d)) := by
    induction d generalizing z s t with
    | zero =>
      rw [pow_zero] at he
      rw [show s = 0 by omega, show t = 0 by omega, pow_zero, pow_zero, one_mul, pow_zero, pow_one]
      exact ⟨1,isUnit_one,fun x hx => by rw [one_mul]; exact (Submodule.one_le.mpr (ho z)) hx⟩
    | succ d ih =>
      rw [pow_succ] at he ⊢
      by_cases h : 2^d ≤ s
      · obtain ⟨b,hb⟩ := (show ∃ b, D (V a * V b) (V z ^ 2) from step a z)
        have h1 := mul (refl (V a ^ (2^d))) (ih b (s-2^d) t (by omega))
        have h2 := power hb (2^d)
        rw [mul_pow, ← pow_mul, mul_comm 2] at h2
        rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le h] at h1
        exact trans h1 h2
      · obtain ⟨b,hb⟩ := (show ∃ b, D (V c * V b) (V z ^ 2) from step c z)
        have h1 := mul (refl (V c ^ (2^d))) (ih b s (t-2^d) (by omega))
        have h2 := power hb (2^d)
        rw [mul_pow, ← pow_mul, mul_comm 2] at h2
        rw [mul_left_comm, ← pow_add, Nat.add_sub_of_le (show 2^d ≤ t by omega)] at h1
        exact trans h1 h2
  let d := (n+1).log2
  let p := 2^d
  have hp : p ≤ n+1 := Nat.log2_self_le (Nat.succ_ne_zero _)
  have hn : n+1 < p*2 := by simpa [p,d,pow_succ] using Nat.lt_log2_self (n := n+1)
  have h1 := dyadic d c (p-1) 0 (by change _ = p; omega)
  have h2 := dyadic d c (n+1-p) (2*p-2-n) (by change _ = p; omega)
  rw [pow_zero,mul_one] at h1
  have h3 := mul (refl (V a ^ (n+1-p))) h1
  have h4 := mul h2 (refl (V c ^ (n+2-p)))
  rw [← pow_add, show n+1-p+(p-1) = n by omega] at h3
  rw [mul_assoc, ← pow_add, show 2*p-2-n+(n+2-p) = 2^d by change _ = p; omega, ← pow_add,
    show 2^d+(n+2-p) = n+2 by change p+_ = _; omega] at h4
  exact trans h3 h4
