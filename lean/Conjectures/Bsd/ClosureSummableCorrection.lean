import Mathlib

private lemma log_le_four_rpow_quarter {x : ℝ} (hx : 1 ≤ x) :
    Real.log x ≤ 4 * x ^ ((1 : ℝ) / 4) := by
  have hxpos : 0 < x := by linarith
  have h1 : Real.log (x ^ ((1 : ℝ) / 4)) ≤ x ^ ((1 : ℝ) / 4) - 1 :=
    Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hxpos _)
  rw [Real.log_rpow hxpos] at h1
  linarith

theorem Conjectures.Bsd.ClosureSummableCorrection : (by
  classical
  exact
    ∀ (S : Set Nat.Primes) (a : Nat.Primes × ℕ+ → ℝ) (h : Nat.Primes → ℕ → ℝ),
      Sᶜ.Finite → (∀ q, |a q| ≤ 2) →
      (∀ᶠ p : Nat.Primes in Filter.cofinite, ∀ k : ℕ+, k.val ≤ 2 → a (p,k) = h p k.val) →
      let u : Nat.Primes × ℕ+ → ℝ := fun q =>
        Real.log (q.1.val : ℝ) * Real.exp (-((q.2.val : ℝ) * Real.log (q.1.val : ℝ)) / 2)
      let K : Nat.Primes × ℕ+ → ℝ := fun q =>
        if q.1 ∈ S ∧ q.2.val ≤ 2 then u q * h q.1 q.2.val else 0
      Summable (fun q => |K q - u q * a q|)) := by
  classical
  intro S a h hSc ha hagree u K
  let f : Nat.Primes × ℕ+ → ℝ := fun q => |K q - u q * a q|
  let f₁ : Nat.Primes × ℕ+ → ℝ := fun q => if q.2.val ≤ 2 then f q else 0
  let f₂ : Nat.Primes × ℕ+ → ℝ := fun q => if q.2.val ≤ 2 then 0 else f q
  have hsplit : f = fun q => f₁ q + f₂ q := by
    ext q
    by_cases hq : q.2.val ≤ 2 <;> simp [f₁, f₂, hq]
  rw [show (fun q => |K q - u q * a q|) = fun q => f₁ q + f₂ q from hsplit]
  refine Summable.add ?_ ?_
  · refine summable_of_ne_finset_zero (s := ?_) ?_
    · have hbad_p : ({p : Nat.Primes | ¬(p ∈ S ∧ ∀ k : ℕ+, k.val ≤ 2 → a (p, k) = h p k.val)}).Finite := by
        have h1 : ({p : Nat.Primes | ¬(∀ k : ℕ+, k.val ≤ 2 → a (p, k) = h p k.val)}).Finite := by
          simpa [Filter.eventually_cofinite] using hagree
        refine (hSc.union h1).subset ?_
        intro p hp
        simp only [Set.mem_setOf_eq, not_and] at hp
        by_cases hpS : p ∈ S
        · exact Or.inr (hp hpS)
        · exact Or.inl hpS
      have hbad_k : ({k : ℕ+ | k.val ≤ 2}).Finite :=
        Set.Finite.preimage Subtype.val_injective.injOn (Set.finite_le_nat 2)
      exact (hbad_p.prod hbad_k).toFinset
    · intro q hq
      simp only [Set.Finite.mem_toFinset, Set.mem_prod, Set.mem_ofPred_eq] at hq
      by_cases hk : q.2.val ≤ 2
      · simp only [f₁, hk, ↓reduceIte, f]
        have hp_ok : q.1 ∈ S ∧ ∀ k : ℕ+, k.val ≤ 2 → a (q.1, k) = h q.1 k.val := by
          by_contra hbad
          exact hq ⟨hbad, hk⟩
        simp only [K, hp_ok.1, hk, and_self, ↓reduceIte, ← hp_ok.2 q.2 hk, sub_self, abs_zero]
      · simp [f₁, hk]
  · let g_p : Nat.Primes → ℝ := fun p => 8 * (p.val : ℝ) ^ (-(5 : ℝ) / 4)
    let g_k : ℕ+ → ℝ := fun k => (Real.exp (-(Real.log 2) / 2)) ^ (k.val - 3)
    have hsum_p : Summable g_p := by
      have hnat : Summable (fun n : ℕ => ((n : ℝ) ^ ((5 : ℝ) / 4))⁻¹) :=
        Real.summable_nat_rpow_inv.mpr (by norm_num)
      have hsub : Summable (fun p : Nat.Primes => ((p.val : ℝ) ^ ((5 : ℝ) / 4))⁻¹) :=
        hnat.comp_injective Subtype.val_injective
      refine (hsub.mul_left 8).congr fun p => ?_
      have hppos : (0 : ℝ) < (p.val : ℝ) := Nat.cast_pos.mpr p.prop.pos
      simp only [g_p]
      rw [neg_div, Real.rpow_neg hppos.le]
    have hsum_k : Summable g_k := by
      let r : ℝ := Real.exp (-(Real.log 2) / 2)
      have hr0 : 0 ≤ r := (Real.exp_pos _).le
      have hr1 : r < 1 := by
        rw [Real.exp_lt_one_iff]
        have : 0 < Real.log 2 := Real.log_pos (by norm_num)
        linarith
      have hgeom : Summable (fun n : ℕ => r ^ n) := summable_geometric_of_lt_one hr0 hr1
      have hshift : Summable (fun n : ℕ => r ^ (n - 3)) := by
        refine (summable_nat_add_iff 3).mp ?_
        simpa using hgeom
      exact hshift.comp_injective Subtype.val_injective
    have hprod : Summable (fun q : Nat.Primes × ℕ+ => g_p q.1 * g_k q.2) :=
      Summable.mul_of_nonneg hsum_p hsum_k (fun _ => by positivity) (fun _ => by positivity)
    refine Summable.of_nonneg_of_le (fun q => by by_cases hk : q.2.val ≤ 2 <;> simp [f₂, f, hk]) ?_ hprod
    intro q
    by_cases hk : q.2.val ≤ 2
    · simp only [f₂, hk, ↓reduceIte]
      positivity
    · simp only [f₂, hk, ↓reduceIte, f, K, and_false, ↓reduceIte, zero_sub, abs_neg]
      have hk3 : 3 ≤ q.2.val := by omega
      have hp2 : (2 : ℝ) ≤ (q.1.val : ℝ) := Nat.cast_le.mpr q.1.prop.two_le
      have hppos : (0 : ℝ) < (q.1.val : ℝ) := by linarith
      have hlog_nonneg : 0 ≤ Real.log (q.1.val : ℝ) := Real.log_nonneg (by linarith)
      have hu_nonneg : 0 ≤ u q := mul_nonneg hlog_nonneg (Real.exp_pos _).le
      rw [abs_mul, abs_of_nonneg hu_nonneg]
      have hlog_bd : Real.log (q.1.val : ℝ) ≤ 4 * (q.1.val : ℝ) ^ ((1 : ℝ) / 4) :=
        log_le_four_rpow_quarter (by linarith)
      have hexp_split : Real.exp (-((q.2.val : ℝ) * Real.log (q.1.val : ℝ)) / 2) =
          (q.1.val : ℝ) ^ (-(3 : ℝ) / 2) *
          (Real.exp (-(Real.log (q.1.val : ℝ)) / 2)) ^ (q.2.val - 3) := by
        rw [← Real.exp_nat_mul, Real.rpow_def_of_pos hppos, ← Real.exp_add]
        congr 1
        have hcast : ((q.2.val - 3 : ℕ) : ℝ) = (q.2.val : ℝ) - 3 := Nat.cast_sub hk3
        rw [hcast]
        ring
      have hexp_le : (Real.exp (-(Real.log (q.1.val : ℝ)) / 2)) ^ (q.2.val - 3) ≤ g_k q.2 := by
        refine pow_le_pow_left₀ (Real.exp_pos _).le ?_ _
        refine Real.exp_le_exp.mpr ?_
        have hlog2 : Real.log 2 ≤ Real.log (q.1.val : ℝ) := Real.log_le_log (by norm_num) hp2
        linarith
      have hrpow_comb : (q.1.val : ℝ) ^ ((1 : ℝ) / 4) * (q.1.val : ℝ) ^ (-(3 : ℝ) / 2) =
          (q.1.val : ℝ) ^ (-(5 : ℝ) / 4) := by
        rw [← Real.rpow_add hppos]
        congr 1; norm_num
      calc u q * |a q|
          ≤ u q * 2 := mul_le_mul_of_nonneg_left (ha q) hu_nonneg
        _ = 2 * Real.log (q.1.val : ℝ) *
            ((q.1.val : ℝ) ^ (-(3 : ℝ) / 2) *
              (Real.exp (-(Real.log (q.1.val : ℝ)) / 2)) ^ (q.2.val - 3)) := by
            simp only [u, hexp_split]; ring
        _ ≤ 2 * (4 * (q.1.val : ℝ) ^ ((1 : ℝ) / 4)) *
            ((q.1.val : ℝ) ^ (-(3 : ℝ) / 2) * g_k q.2) := by
            have h1 : 2 * Real.log (q.1.val : ℝ) ≤ 2 * (4 * (q.1.val : ℝ) ^ ((1 : ℝ) / 4)) := by linarith
            have h2 : (q.1.val : ℝ) ^ (-(3 : ℝ) / 2) * (Real.exp (-(Real.log (q.1.val : ℝ)) / 2)) ^ (q.2.val - 3) ≤
                (q.1.val : ℝ) ^ (-(3 : ℝ) / 2) * g_k q.2 :=
              mul_le_mul_of_nonneg_left hexp_le (by positivity)
            exact mul_le_mul h1 h2 (by positivity) (by positivity)
        _ = g_p q.1 * g_k q.2 := by
            simp only [g_p]
            have : 2 * (4 * (q.1.val : ℝ) ^ ((1 : ℝ) / 4)) * ((q.1.val : ℝ) ^ (-(3 : ℝ) / 2) * g_k q.2) =
                8 * ((q.1.val : ℝ) ^ ((1 : ℝ) / 4) * (q.1.val : ℝ) ^ (-(3 : ℝ) / 2)) * g_k q.2 := by ring
            rw [this, hrpow_comb]
