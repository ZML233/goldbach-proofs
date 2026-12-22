import Mathlib

theorem Conjectures.Bsd.ClosureBsdEcJetPowEqZero : (by classical exact ∀ {J R : Type} [CommRing R] {s : Finset J} {u : J → R} {d : J → ℕ} (hu : ∀ j ∈ s, (u j)^(d j) = 0) {v : R} (hv : v ∈ Ideal.span (u '' (s : Set J))) {k : ℕ} (hk : ∑ j ∈ s, d j ≤ k) (hk0 : s.Nonempty ∨ 0 < k), v^k = 0) := by
  classical
  intro J R _ s u d hu v hv k hk hk0
  revert hu v k
  refine Finset.induction_on s ?_ ?_
  · intro _ v hv k _ hk0
    have hkpos : 0 < k := hk0.resolve_left (by simp)
    simp only [Finset.coe_empty, Set.image_empty, Ideal.span_empty, Ideal.mem_bot] at hv
    rw [hv, zero_pow hkpos.ne']
  · intro a s ha ih hu v hv k hk hk0
    have hua : u a ^ d a = 0 := hu a (Finset.mem_insert_self a s)
    have hus : ∀ j ∈ s, u j ^ d j = 0 := fun j hj => hu j (Finset.mem_insert_of_mem hj)
    rw [Finset.sum_insert ha] at hk
    by_cases hd0 : d a = 0
    · rw [hd0, pow_zero] at hua
      have hsub : ∀ x y : R, x = y := fun x y => by
        calc x = x * 1 := (mul_one x).symm
          _ = x * 0 := by rw [hua]
          _ = 0 := mul_zero x
          _ = y * 0 := (mul_zero y).symm
          _ = y * 1 := by rw [hua]
          _ = y := mul_one y
      exact hsub _ _
    · have hdpos : 1 ≤ d a := Nat.pos_of_ne_zero hd0
      have hv' : ∃ c : R, ∃ w ∈ Ideal.span (u '' (s : Set J)), v = c * u a + w := by
        have hsp : Ideal.span (u '' ((insert a s : Finset J) : Set J)) =
            Ideal.span ({u a} : Set R) ⊔ Ideal.span (u '' (s : Set J)) := by
          rw [Finset.coe_insert, Set.image_insert_eq, ← Set.singleton_union, Ideal.span_union]
        rw [hsp, Submodule.mem_sup] at hv
        obtain ⟨x, hx, w, hw, hxw⟩ := hv
        rw [Ideal.mem_span_singleton'] at hx
        obtain ⟨c, rfl⟩ := hx
        exact ⟨c, w, hw, hxw.symm⟩
      obtain ⟨c, w, hw, rfl⟩ := hv'
      rw [add_pow]
      refine Finset.sum_eq_zero ?_
      intro r hr
      rw [Finset.mem_range] at hr
      by_cases hda : d a ≤ r
      · have : (c * u a) ^ r = 0 := by
          rw [mul_pow]
          have : u a ^ r = 0 := by
            obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hda
            rw [pow_add, hua, zero_mul]
          rw [this, mul_zero]
        rw [this, zero_mul, zero_mul]
      · have hkr : ∑ j ∈ s, d j ≤ k - r := by omega
        have hpos : 0 < k - r := by omega
        rw [ih hus hw hkr (Or.inr hpos), mul_zero, zero_mul]
