import Mathlib

theorem Conjectures.Goldbach.ExplorepEZeroSignKurtosis : (by
  classical
  exact
    ∀ (N : ℕ) [NeZero N], 8 ≤ N → Even N →
    let O := (Finset.univ : Finset (DirichletCharacter ℂ N)).filter (fun χ => χ (-1) = -1)
    let I := (Finset.range N).filter (fun m => 3*m > N ∧ 2*m < N ∧ m.Coprime N)
    let w := fun m : ℕ => (1 - (6*(m:ℝ)/(N:ℝ)-3)^2)^2
    let v := fun m : ℕ => if m.Prime then Real.log (m:ℝ) else 0
    let A := fun χ : DirichletCharacter ℂ N => ∑ m ∈ I, ((w m * v m : ℝ) : ℂ) * χ (m : ZMod N)
    let B := fun χ : DirichletCharacter ℂ N => ∑ m ∈ I, ((w m * v (N-m) : ℝ) : ℂ) * χ (m : ZMod N)
    let X := fun χ : DirichletCharacter ℂ N => (A χ * star (B χ)).re
    let M := ∑ χ ∈ O, X χ
    let R := fun S : Finset (DirichletCharacter ℂ N) => ∑ χ ∈ O, if χ ∈ S then X χ else -X χ
    (∑ S ∈ O.powerset, (R S)^4) = (2:ℝ)^O.card *
      (3*(∑ χ ∈ O, (X χ)^2)^2 - 2*(∑ χ ∈ O, (X χ)^4))) := by
  classical
  intro N _ _hN _hEven O I w v A B X _M R
  have hgen : ∀ (s : Finset (DirichletCharacter ℂ N)),
      (∑ S ∈ s.powerset, (∑ χ ∈ s, if χ ∈ S then X χ else -X χ) ^ 2) =
        (2 : ℝ) ^ s.card * (∑ χ ∈ s, (X χ) ^ 2) ∧
      (∑ S ∈ s.powerset, (∑ χ ∈ s, if χ ∈ S then X χ else -X χ) ^ 4) =
        (2 : ℝ) ^ s.card * (3 * (∑ χ ∈ s, (X χ) ^ 2) ^ 2 - 2 * (∑ χ ∈ s, (X χ) ^ 4)) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp
    | @insert a s ha ih =>
      obtain ⟨ih2, ih4⟩ := ih
      have hdisj : Disjoint s.powerset (s.powerset.image (insert a)) := by
        refine Finset.disjoint_left.mpr fun S hS hS' => ?_
        have hnot : a ∉ S := fun hmem => ha (Finset.mem_powerset.mp hS hmem)
        rcases Finset.mem_image.mp hS' with ⟨T, _, rfl⟩
        exact hnot (Finset.mem_insert_self a T)
      have hinj : ∀ T1 ∈ s.powerset, ∀ T2 ∈ s.powerset,
          insert a T1 = insert a T2 → T1 = T2 := by
        intro T1 hT1 T2 hT2 heq
        have h1 : a ∉ T1 := fun h => ha (Finset.mem_powerset.mp hT1 h)
        have h2 : a ∉ T2 := fun h => ha (Finset.mem_powerset.mp hT2 h)
        have := congrArg (fun U => U.erase a) heq
        simpa [Finset.erase_insert h1, Finset.erase_insert h2] using this
      have hR_out : ∀ S ∈ s.powerset,
          (∑ χ ∈ insert a s, if χ ∈ S then X χ else -X χ) =
            -X a + ∑ χ ∈ s, if χ ∈ S then X χ else -X χ := by
        intro S hS
        have hnot : a ∉ S := fun h => ha (Finset.mem_powerset.mp hS h)
        rw [Finset.sum_insert ha, if_neg hnot]
      have hR_in : ∀ S ∈ s.powerset,
          (∑ χ ∈ insert a s, if χ ∈ insert a S then X χ else -X χ) =
            X a + ∑ χ ∈ s, if χ ∈ S then X χ else -X χ := by
        intro S _hS
        rw [Finset.sum_insert ha, if_pos (Finset.mem_insert_self a S)]
        congr 1
        refine Finset.sum_congr rfl fun χ hχ => ?_
        have hne : χ ≠ a := fun h => ha (h ▸ hχ)
        simp [hne]
      have hsplit : ∀ (g : ℝ → ℝ),
          (∑ S ∈ (insert a s).powerset,
            g (∑ χ ∈ insert a s, if χ ∈ S then X χ else -X χ)) =
          ∑ S ∈ s.powerset,
            (g (-X a + ∑ χ ∈ s, if χ ∈ S then X χ else -X χ) +
             g (X a + ∑ χ ∈ s, if χ ∈ S then X χ else -X χ)) := by
        intro g
        rw [Finset.powerset_insert, Finset.sum_union hdisj, Finset.sum_image hinj]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun S hS => ?_
        rw [hR_out S hS, hR_in S hS]
      have hcard_pow : (2 : ℝ) ^ s.card = (s.powerset.card : ℝ) := by
        rw [Finset.card_powerset, Nat.cast_pow, Nat.cast_ofNat]
      have hcard_ins : (2 : ℝ) ^ (insert a s).card = 2 * (2 : ℝ) ^ s.card := by
        rw [Finset.card_insert_of_notMem ha, pow_succ]; ring
      constructor
      · rw [hsplit (fun t => t ^ 2)]
        have hterm : ∀ S ∈ s.powerset,
            (-X a + ∑ χ ∈ s, if χ ∈ S then X χ else -X χ) ^ 2 +
            (X a + ∑ χ ∈ s, if χ ∈ S then X χ else -X χ) ^ 2 =
            2 * (X a) ^ 2 + 2 * (∑ χ ∈ s, if χ ∈ S then X χ else -X χ) ^ 2 := by
          intro S _; ring
        rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
          ← Finset.mul_sum, ih2, ← hcard_pow, hcard_ins, Finset.sum_insert ha]
        ring
      · rw [hsplit (fun t => t ^ 4)]
        have hterm : ∀ S ∈ s.powerset,
            (-X a + ∑ χ ∈ s, if χ ∈ S then X χ else -X χ) ^ 4 +
            (X a + ∑ χ ∈ s, if χ ∈ S then X χ else -X χ) ^ 4 =
            2 * (X a) ^ 4 +
            12 * (X a) ^ 2 * (∑ χ ∈ s, if χ ∈ S then X χ else -X χ) ^ 2 +
            2 * (∑ χ ∈ s, if χ ∈ S then X χ else -X χ) ^ 4 := by
          intro S _; ring
        rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_add_distrib,
          Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.mul_sum,
          ih2, ih4, ← hcard_pow, hcard_ins, Finset.sum_insert ha, Finset.sum_insert ha]
        ring
  exact (hgen O).2
