import Mathlib

theorem Conjectures.Bsd.ClosureDlModulateCubicQuadratic : (by classical exact ∀ {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V] {A B : Submodule R V} {p : R} {k : Module.End R V}, (∀ x ∈ A, ∃ n : ℕ, p ^ n • x = 0) → (∀ x ∈ A, ∃ y ∈ A, p • y = x) → (∀ x ∈ B, ∃ y ∈ B, p • y = x) → (∀ x ∈ A, k x ∈ A) → (∀ x ∈ B, k x ∈ B) → (∀ x : V, p • x = 0 → (x ∈ A ↔ x ∈ B)) → (∀ x ∈ A, k (k (k x)) = p • k x) → (∀ x ∈ B, k (k x) = p • x) → ∀ x ∈ A, k (k x) = p • x) := by
  classical
  intro R V _ _ _ A B p k ht divA divB kA kB htor hcubic hquad x hx
  have htwo : ∀ {x : V}, x ∈ A → k x = 0 → p • p • x = 0 → p • x = 0 := by
    intro x hx hk hp2
    have hpx_tor : p • p • x = 0 := hp2
    have hpxB : p • x ∈ B := by
      have hiff := htor (p • x) hpx_tor
      exact hiff.mp (A.smul_mem p hx)
    obtain ⟨y, hyB, hpy⟩ := divB (p • x) hpxB
    have hkpy : p • k y = 0 := by
      calc
        p • k y = k (p • y) := (k.map_smul p y).symm
        _ = k (p • x) := by rw [hpy]
        _ = p • k x := k.map_smul p x
        _ = 0 := by rw [hk, smul_zero]
    have hkyB : k y ∈ B := kB y hyB
    have hkyA : k y ∈ A := (htor (k y) hkpy).mpr hkyB
    obtain ⟨z, hzA, hpz⟩ := divA (k y) hkyA
    have hwA : k z - x ∈ A := A.sub_mem (kA z hzA) hx
    have hpw : p • (k z - x) = 0 := by
      calc
        p • (k z - x) = p • k z - p • x := smul_sub _ _ _
        _ = k (p • z) - p • x := by rw [k.map_smul]
        _ = k (k y) - p • x := by rw [hpz]
        _ = p • y - p • x := by rw [hquad y hyB]
        _ = 0 := by rw [hpy]; exact sub_self _
    have hwB : k z - x ∈ B := (htor (k z - x) hpw).mp hwA
    have hq := hquad (k z - x) hwB
    have hcalc : k (k (k z - x)) = p • x := by
      rw [map_sub, map_sub]
      rw [hcubic z hzA]
      rw [← k.map_smul, hpz, hquad y hyB, hpy]
      simp [hk]
    have hz0 : k (k (k z - x)) = 0 := by
      rw [hq, hpw]
    rw [hcalc] at hz0
    exact hz0
  have hz : ∀ {x : V}, x ∈ A → k x = 0 → p • x = 0 := by
    intro y hy hky
    obtain ⟨n, hn⟩ := ht y hy
    induction n generalizing y with
    | zero =>
      have hy0 : y = 0 := by simpa [pow_zero] using hn
      rw [hy0, smul_zero]
    | succ n ih =>
      have hpyA : p • y ∈ A := A.smul_mem p hy
      have hkpy : k (p • y) = 0 := by rw [k.map_smul, hky, smul_zero]
      have hpow : p ^ n • (p • y) = 0 := by
        simpa [pow_succ, smul_smul, mul_comm, mul_left_comm, mul_assoc] using hn
      have hp2y : p • p • y = 0 := by
        exact ih hpyA hkpy hpow
      exact htwo hy hky hp2y
  obtain ⟨y, hyA, hpy⟩ := divA x hx
  let z : V := k (k y) - p • y
  have hzA : z ∈ A := by
    dsimp [z]
    exact A.sub_mem (kA (k y) (kA y hyA)) (A.smul_mem p hyA)
  have hkz : k z = 0 := by
    dsimp [z]
    rw [map_sub, hcubic y hyA, ← k.map_smul]
    exact sub_self _
  have hpz : p • z = 0 := hz hzA hkz
  have hpz' : k (k x) - p • x = 0 := by
    calc
      k (k x) - p • x = p • k (k y) - p • x := by
        rw [← hpy, k.map_smul, k.map_smul]
      _ = p • (k (k y) - x) := by rw [smul_sub]
      _ = p • (k (k y) - p • y) := by rw [hpy]
      _ = 0 := hpz
  exact sub_eq_zero.mp hpz'
