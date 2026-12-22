import Conjectures.Goldbach.RoughSignedMixturesLeastPrimeSieve.Mix

-- The explicit prime-counting and Mertens estimates are due to lixiang90.
noncomputable section
open Finset
open scoped Classical
open AnalyticNumberTheory.PrimeDistribution
namespace QMix
namespace CountsAux

variable {N : ℕ}

private lemma reflected (f : ℕ → Finset ℕ) (T : Finset ℕ)
    (hs : ∀ p, f p ⊆ I N p) (ht : ∀ p n, n ∈ f p → N-n ∈ T) :
    (∑ p ∈ P N, ((f p).card:ℝ)) ≤ (T.card:ℝ) := by
  have hd : (P N : Set ℕ).PairwiseDisjoint f := by
    intro p _ q _ hpq
    refine disjoint_left.mpr fun n hn hn' => hpq ?_
    exact ((mem_filter.mp (hs p hn)).2.1).symm.trans (mem_filter.mp (hs q hn')).2.1
  have hb : ∀ n ∈ (P N).biUnion f, n < N := by
    intro n hn
    obtain ⟨p,_,h⟩ := mem_biUnion.mp hn
    exact (mem_Ico.mp (mem_filter.mp (hs p h)).1).2
  rw [← Nat.cast_sum, ← card_biUnion hd, Nat.cast_le]
  apply card_le_card_of_injOn (fun n => N-n)
  · intro n hn
    obtain ⟨p,_,h⟩ := mem_biUnion.mp hn
    exact ht p n h
  · intro a ha b hb' hab
    have haN := hb a ha
    have hbN := hb b hb'
    dsimp at hab
    omega

private lemma prime_count (g : Good N) :
    (∑ p ∈ P N, ((I N p).card:ℝ)) ≤ (2 * Real.log 4 + 2) * N / L N := by
  have hn : (1:ℝ) < N := by exact_mod_cast (show 1 < N by have := g.big; omega)
  have h := primePi_le_explicit hn
  rw [primePi_eq_card_primesLE, Nat.floor_natCast, ← mul_div_assoc] at h
  refine (reflected (N := N) (I N) (Nat.primesLE N) (fun _ => Subset.rfl) ?_).trans h
  intro p n hn
  exact Nat.mem_primesLE.mpr ⟨Nat.sub_le _ _, (mem_filter.mp hn).2.2.2.2.2⟩

private lemma short_count (g : Good N) :
    (∑ p ∈ P N, ((short N p).card:ℝ)) ≤ (N:ℝ) / L N^8 := by
  have hl := g.logpos
  refine (reflected (N := N) (short N) (Icc 1 ⌊(N:ℝ) / L N^8⌋₊)
    (fun _ => filter_subset _ _) ?_).trans ?_
  · intro p n hn
    obtain ⟨hi,hle⟩ := mem_filter.mp hn
    exact mem_Icc.mpr ⟨(mem_filter.mp hi).2.2.2.2.2.one_le, Nat.le_floor hle⟩
  · rw [Nat.card_Icc, Nat.add_sub_cancel]
    exact Nat.floor_le (by positivity)

private lemma reciprocal :
    (∑ p ∈ P N, 1 / ((p:ℝ)-2)) ≤ 3 * ∑ p ∈ Nat.primesLE N, (p:ℝ)⁻¹ := by
  rw [mul_sum]
  calc
    _ ≤ ∑ p ∈ P N, 3 * (p:ℝ)⁻¹ := by
      refine sum_le_sum fun p hp => ?_
      have h : (3:ℝ) ≤ p := by exact_mod_cast (PP hp).1
      rw [← div_eq_mul_inv, div_le_div_iff₀ (by linarith) (by linarith)]
      linarith
    _ ≤ _ := by
      refine sum_le_sum_of_subset_of_nonneg ?_ (fun p _ _ => by positivity)
      exact fun p hp => Nat.mem_primesLE.mpr ⟨(PP hp).2.1.le, (PP hp).2.2.1⟩

private def B := |meisselMertensConstant| + 2 * mertensOneBound

private lemma reciprocals (g : Good N) :
    (∑ p ∈ P N, 1 / ((p:ℝ)-2)) ≤ 3 * (1 + B) * A N := by
  have hn : (2:ℝ) ≤ N := by exact_mod_cast (show 2 ≤ N by have := g.big; omega)
  have h := (abs_le.mp (abs_mertens_two_sub_le hn)).2
  rw [Nat.floor_natCast] at h
  have hm := mertensOneBound_pos
  have hb : 0 ≤ B := by unfold B; positivity
  have hr : 2 * mertensOneBound / L N ≤ 2 * mertensOneBound :=
    div_le_self (by positivity) g.one
  have hh : (∑ p ∈ Nat.primesLE N, (p:ℝ)⁻¹) ≤ A N + B := by
    unfold A B
    unfold L at hr ⊢
    linarith only [h, hr, le_abs_self meisselMertensConstant]
  refine reciprocal.trans ?_
  linarith only [hh, le_mul_of_one_le_right hb g.A1]

end CountsAux
open CountsAux

theorem counts : ∃ J : ℝ, 1 ≤ J ∧ ∀ N : ℕ, Good N →
    (∑ p ∈ P N, ((I N p).card:ℝ)) ≤ J * N / L N ∧
    (∑ p ∈ P N, ((short N p).card:ℝ)) ≤ (N:ℝ) / L N^8 ∧
    (∑ p ∈ P N, 1 / ((p:ℝ)-2)) ≤ J * A N := by
  let J := max 1 (max (2 * Real.log 4 + 2) (3 * (1 + B)))
  refine ⟨J, le_max_left _ _, fun N g => ⟨(prime_count g).trans ?_, short_count g,
    (reciprocals g).trans ?_⟩⟩
  · exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _))
        (Nat.cast_nonneg _)) g.logpos.le
  · exact mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _))
      (zero_le_one.trans g.A1)

end QMix
