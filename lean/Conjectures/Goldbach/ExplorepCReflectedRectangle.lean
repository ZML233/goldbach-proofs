import Mathlib

theorem Conjectures.Goldbach.ExplorepCReflectedRectangle : (by
  classical
  exact
    ∀ (N : ℕ) [NeZero N], 8 ≤ N → Even N →
    let I := (Finset.range N).filter (fun m => N ≤ 4*m ∧ 4*m ≤ 3*N ∧ m.Coprime N ∧ (N-m).Prime)
    let B := I.filter (fun m => m.Prime)
    let Q := I.filter (fun m => ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ m = a*b)
    let A := B ∪ Q
    ∀ q a b : ℕ, 0 < q → q ∣ N → a < q → b < q → (a+b) % q = 0 →
      let c := fun (S : Finset ℕ) (t : ℕ) => ((S.filter (fun m => m % q = t)).card : ℤ)
      c A a * c Q b - c A b * c Q a = c B a * (c Q b - c Q a)) := by
  classical
  intro N _ hN hEven
  dsimp only
  set I : Finset ℕ := (Finset.range N).filter
    (fun m => N ≤ 4*m ∧ 4*m ≤ 3*N ∧ m.Coprime N ∧ (N-m).Prime) with hI
  set B : Finset ℕ := I.filter (fun m => m.Prime) with hB
  set Q : Finset ℕ := I.filter
    (fun m => ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ m = a*b) with hQ
  set A : Finset ℕ := B ∪ Q with hA
  intro q a b hqpos hqN haq hbq hab
  have hBQ_disj : Disjoint B Q := by
    rw [Finset.disjoint_left]
    intro m hmB hmQ
    rw [hB, Finset.mem_filter] at hmB
    rw [hQ, Finset.mem_filter] at hmQ
    obtain ⟨_, hmP⟩ := hmB
    obtain ⟨_, a0, b0, haP, hbP, hmab⟩ := hmQ
    have hdiva : a0 ∣ m := ⟨b0, hmab⟩
    have ha1 : a0 ≠ 1 := by
      have := haP.two_le
      omega
    have hmeqa : m = a0 := (hmP.dvd_iff_eq ha1).mp hdiva
    have hab' : a0 = a0 * b0 := hmeqa.symm.trans hmab
    have ha_pos : 0 < a0 := haP.pos
    have hb1 : b0 = 1 := by
      apply Nat.eq_of_mul_eq_mul_left ha_pos
      rw [Nat.mul_one]
      exact hab'.symm
    have := hbP.two_le
    omega
  have le_N_of_memB : ∀ {m : ℕ}, m ∈ B → m ≤ N := by
    intro m hm
    rw [hB, Finset.mem_filter] at hm
    obtain ⟨hmI, hmP⟩ := hm
    rw [hI, Finset.mem_filter, Finset.mem_range] at hmI
    obtain ⟨_, h1, h2, _, _⟩ := hmI
    have hm2 : 2 ≤ m := hmP.two_le
    omega
  have memB_reflect : ∀ {m : ℕ}, m ∈ B → N - m ∈ B := by
    intro m hmB
    rw [hB, Finset.mem_filter] at hmB ⊢
    obtain ⟨hmI, hmP⟩ := hmB
    rw [hI, Finset.mem_filter, Finset.mem_range] at hmI
    obtain ⟨_, h1, h2, hcop, hNmP⟩ := hmI
    have hm2 : 2 ≤ m := hmP.two_le
    have hm_le_N : m ≤ N := by omega
    refine ⟨?_, hNmP⟩
    rw [hI, Finset.mem_filter, Finset.mem_range]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · omega
    · omega
    · omega
    · exact (Nat.coprime_self_sub_left hm_le_N).mpr hcop
    · have hsub : N - (N - m) = m := by omega
      rw [hsub]
      exact hmP
  have residue_reflect : ∀ m : ℕ, m ≤ N → ∀ r s : ℕ, r < q → s < q →
      (r + s) % q = 0 → m % q = r → (N - m) % q = s := by
    intro m hmN r s hr hs hrs hmr
    have hmr' : m ≡ r [MOD q] := by
      rw [Nat.ModEq, hmr, Nat.mod_eq_of_lt hr]
    have hsr : (s + r) % q = 0 := by
      rw [Nat.add_comm]
      exact hrs
    have hsum' : s + r ≡ 0 [MOD q] := by
      rw [Nat.ModEq, hsr, Nat.zero_mod]
    have hN0 : N ≡ 0 [MOD q] := Nat.modEq_zero_iff_dvd.mpr hqN
    have hNrs : N ≡ s + r [MOD q] := hN0.trans hsum'.symm
    have h1 : N - m + m ≡ s + r [MOD q] := by
      rw [Nat.sub_add_cancel hmN]
      exact hNrs
    have h2 : N - m ≡ s [MOD q] := hmr'.add_right_cancel h1
    simpa [Nat.ModEq, Nat.mod_eq_of_lt hs] using h2
  have hcB : ((B.filter (fun m => m % q = b)).card : ℤ) =
      ((B.filter (fun m => m % q = a)).card : ℤ) := by
    have hs : (B.filter (fun m => m % q = a)).card =
        (B.filter (fun m => m % q = b)).card := by
      refine Finset.card_bij (fun m _ => N - m) ?_ ?_ ?_
      · intro m hm
        rw [Finset.mem_filter] at hm ⊢
        obtain ⟨hmB, hmres⟩ := hm
        have hmN : m ≤ N := le_N_of_memB hmB
        exact ⟨memB_reflect hmB, residue_reflect m hmN a b haq hbq hab hmres⟩
      · intro m1 hm1 m2 hm2 heq
        have h1 : m1 ≤ N := le_N_of_memB (Finset.mem_filter.mp hm1).1
        have h2 : m2 ≤ N := le_N_of_memB (Finset.mem_filter.mp hm2).1
        omega
      · intro y hy
        rw [Finset.mem_filter] at hy
        obtain ⟨hyB, hyres⟩ := hy
        have hyN : y ≤ N := le_N_of_memB hyB
        refine ⟨N - y, ?_, ?_⟩
        · rw [Finset.mem_filter]
          refine ⟨memB_reflect hyB, ?_⟩
          have hba : (b + a) % q = 0 := by
            rw [Nat.add_comm]
            exact hab
          exact residue_reflect y hyN b a hbq haq hba hyres
        · omega
    exact_mod_cast hs.symm
  have hcA : ∀ t : ℕ, ((A.filter (fun m => m % q = t)).card : ℤ) =
      ((B.filter (fun m => m % q = t)).card : ℤ) +
        ((Q.filter (fun m => m % q = t)).card : ℤ) := by
    intro t
    have hdisj' : Disjoint (B.filter (fun m => m % q = t))
        (Q.filter (fun m => m % q = t)) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      exact (Finset.disjoint_left.mp hBQ_disj)
        (Finset.mem_filter.mp hx1).1 (Finset.mem_filter.mp hx2).1
    have hfilter : A.filter (fun m => m % q = t) =
        B.filter (fun m => m % q = t) ∪ Q.filter (fun m => m % q = t) := by
      rw [hA, Finset.filter_union]
    rw [hfilter, Finset.card_union_of_disjoint hdisj']
    push_cast
    ring
  rw [hcA a, hcA b, hcB]
  ring
