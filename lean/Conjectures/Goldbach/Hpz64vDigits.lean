import Mathlib

theorem Conjectures.Goldbach.Hpz64vDigits : (by
  classical
  exact
    ∀ (m p d a : ℕ), 0 < m → 1 < p → 0 < d → d ∣ m → Nat.Coprime m p →
      let S := fun (u r : ℕ) => (u : ℚ) - 1 - 2 * ((r % u : ℕ) : ℚ)
      ∃ f : ℕ → ℕ, Set.BijOn f (↑(Finset.range p) : Set ℕ) (↑(Finset.range p) : Set ℕ) ∧
        ∀ j ∈ Finset.range p, S (d * p) (a + m * j) - S d (a + m * j) = (d : ℚ) * S p (f j)) := by
  classical
  intro m p d a hm hp hd hdm hcop
  dsimp only
  haveI : NeZero p := ⟨by omega⟩
  set k : ℕ := m / d with hk
  have hdmul : d * k = m := by
    rw [hk]
    exact Nat.mul_div_cancel' hdm
  have hcopk : Nat.Coprime k p := by
    refine Nat.Coprime.coprime_dvd_left (m := k) (k := m) ?_ hcop
    refine ⟨d, ?_⟩
    rw [mul_comm k d]
    exact hdmul.symm
  set q : ℕ := a / d with hq
  set s : ℕ := a % d with hs
  have ha : d * q + s = a := by
    rw [hq, hs]
    exact Nat.div_add_mod a d
  let u : ZMod p := (k : ZMod p)
  have hu : IsUnit u := (ZMod.isUnit_iff_coprime k p).mpr hcopk
  let v : ZMod p := ((hu.unit⁻¹ : (ZMod p)ˣ) : ZMod p)
  have huv : u * v = 1 := by
    have h := hu.unit.mul_inv
    simpa [u, v, hu.unit_spec] using h
  let F : ZMod p → ZMod p := fun x => (q : ZMod p) + u * x
  have hF_inj : Function.Injective F := by
    intro x y hxy
    have h1 : u * x = u * y := by
      have hsub := congrArg (fun z => z - (q : ZMod p)) hxy
      simpa [F] using hsub
    have h2 := congrArg (fun z => v * z) h1
    have hx : v * (u * x) = x := by rw [← mul_assoc, mul_comm v u, huv, one_mul]
    have hy : v * (u * y) = y := by rw [← mul_assoc, mul_comm v u, huv, one_mul]
    rwa [hx, hy] at h2
  have hF_val : ∀ y : ZMod p, F (v * (y - (q : ZMod p))) = y := by
    intro y
    have h1 : u * (v * (y - (q : ZMod p))) = y - (q : ZMod p) := by
      rw [← mul_assoc, huv, one_mul]
    simp only [F, h1]
    abel
  let f : ℕ → ℕ := fun j => (F (j : ZMod p)).val
  have hf_val : ∀ j : ℕ, j < p → f j = (q + k * j) % p := by
    intro j hj
    have hEq : F (j : ZMod p) = ((q + k * j : ℕ) : ZMod p) := by
      simp only [F, u]
      push_cast
      ring
    simp only [f]
    rw [hEq, ZMod.val_natCast]
  have hbij : Set.BijOn f (↑(Finset.range p) : Set ℕ) (↑(Finset.range p) : Set ℕ) := by
    refine ⟨?_, ?_, ?_⟩
    · intro j hj
      simp only [Finset.mem_coe, Finset.mem_range] at hj ⊢
      simp only [f]
      exact ZMod.val_lt (F (j : ZMod p))
    · intro x hx y hy hxy
      simp only [Finset.mem_coe, Finset.mem_range] at hx hy
      have hval : (F (x : ZMod p)).val = (F (y : ZMod p)).val := hxy
      have hFxy : F (x : ZMod p) = F (y : ZMod p) := ZMod.val_injective p hval
      have hxyZ : (x : ZMod p) = (y : ZMod p) := hF_inj hFxy
      have h := congrArg ZMod.val hxyZ
      simpa [ZMod.val_cast_of_lt hx, ZMod.val_cast_of_lt hy] using h
    · intro y hy
      simp only [Finset.mem_coe, Finset.mem_range] at hy
      let w : ZMod p := v * ((y : ZMod p) - (q : ZMod p))
      have hwF : F w = (y : ZMod p) := hF_val (y : ZMod p)
      refine ⟨w.val, ?_, ?_⟩
      · simp only [Finset.mem_coe, Finset.mem_range]
        exact ZMod.val_lt w
      · have hcast : ((w.val : ℕ) : ZMod p) = w := ZMod.natCast_zmod_val w
        simp only [f]
        rw [hcast, hwF]
        exact ZMod.val_cast_of_lt hy
  refine ⟨f, hbij, ?_⟩
  intro j hj
  have hjlt : j < p := Finset.mem_range.mp hj
  set T : ℕ := q + k * j with hT
  have hfj : f j = T % p := hf_val j hjlt
  have hfjlt : f j < p := by
    rw [hfj]
    exact Nat.mod_lt T (by omega)
  have hfjmod : f j % p = f j := Nat.mod_eq_of_lt hfjlt
  have hr : a + m * j = s + d * T := by
    rw [← ha, ← hdmul]
    simp only [T]
    ring
  have hmodd : (a + m * j) % d = s := by
    rw [hr, Nat.add_mul_mod_self_left s d T]
    exact Nat.mod_eq_of_lt (Nat.mod_lt a hd)
  have hRlt : s + d * (T % p) < d * p := by
    have hslt : s < d := Nat.mod_lt a hd
    have htlt : T % p < p := Nat.mod_lt T (by omega)
    have hle : d * (T % p) + d ≤ d * p := by
      have h1 : T % p + 1 ≤ p := by omega
      have h2 := Nat.mul_le_mul_left d h1
      simpa [Nat.mul_add, Nat.mul_one] using h2
    omega
  have hmoddp : (a + m * j) % (d * p) = s + d * (T % p) := by
    rw [hr]
    have hTrep : T = p * (T / p) + T % p := (Nat.div_add_mod T p).symm
    have hr' : s + d * T = (d * p) * (T / p) + (s + d * (T % p)) := by
      conv_lhs => rw [hTrep]
      ring
    rw [hr', Nat.mul_add_mod (d * p) (T / p) (s + d * (T % p))]
    exact Nat.mod_eq_of_lt hRlt
  rw [hmodd, hmoddp, hfjmod, ← hfj]
  push_cast
  ring
