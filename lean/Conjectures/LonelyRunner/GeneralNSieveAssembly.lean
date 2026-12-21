import Mathlib
import Conjectures.LonelyRunner.GeneralRealToPrimitiveIntegerReduction
import Conjectures.LonelyRunner.GeneralTentFourierHeightBound
import Conjectures.LonelyRunner.GeneralLacunaryAndPrejumpEliminations
import Conjectures.LonelyRunner.ReducedDenominatorTest

theorem Conjectures.LonelyRunner.GeneralNSieveAssembly : (by
  classical
  let ρ : ℝ → ℝ := fun x => min (Int.fract x) (1 - Int.fract x)
  exact
    (∀ (n : ℕ), 2 ≤ n →
      let N : ℕ := n + 1
      let H : ℕ := n * (n * N) ^ N
      ∀ w : Fin n → ℕ, StrictMono w → (∀ j : Fin n, 0 < w j) →
        Finset.univ.gcd w = 1 →
        (∃ i j : Fin n, i.val + 1 = j.val ∧ (N - 2) * w j < 2 * (N - 1) * w i) →
        (∀ D : ℕ, 2 ≤ D → D ≤ 2 * N → (∀ j : Fin n, w j % D ≠ 0) →
          N < D ∧ ∀ b : ℕ, 0 < b → b < D → Nat.Coprime b D →
            ∃ j : Fin n, w j % D = b ∨ w j % D = D - b) →
        (∀ (p a : ℕ) (last : Fin n),
          (∀ j : Fin n, j ≤ last) →
          p.Prime → N < p → p < 2 * N →
          (∀ j : Fin n, w j % p ≠ 0) →
          (a * w last) % p = 1 →
          let m : ℕ := if 2 * p ≤ 3 * N then 2 else 3
          ∃ j : Fin n, j ≠ last ∧ ρ ((a : ℝ) * (w j : ℝ) / (p : ℝ)) < (m : ℝ) / (p : ℝ)) →
        let V : Submodule ℚ (Fin n → ℚ) :=
          Submodule.span ℚ {y : Fin n → ℚ | ∃ z : Fin n → ℤ,
            (∀ j : Fin n, (z j).natAbs ≤ H) ∧
            (∑ j : Fin n, z j * (w j : ℤ)) = 0 ∧
            ∀ j : Fin n, y j = (z j : ℚ)}
        Module.finrank ℚ V = n - 1 →
        (∀ j : Fin n, w j ≤ (n * H) ^ (n - 1)) →
        ∃ t : ℝ, 0 < t ∧ ∀ j : Fin n, 1 / (N : ℝ) ≤ ρ ((w j : ℝ) * t)) →
    (∀ (N : ℕ), 2 ≤ N → ∀ v : Fin N → ℝ, Function.Injective v →
      ∀ i : Fin N, ∃ t : ℝ, 0 < t ∧
        ∀ j : Fin N, j ≠ i → 1 / (N : ℝ) ≤ ρ ((v j - v i) * t))) := by
  classical
  intro ρ core
  let P : ℕ → Prop := fun M => ∀ w : Fin (M - 1) → ℕ, StrictMono w → (∀ k, 0 < w k) →
    Finset.univ.gcd w = 1 → ∃ t : ℝ, 0 < t ∧ ∀ k, 1 / (M : ℝ) ≤ ρ ((w k : ℝ) * t)
  suffices hp : ∀ M, 2 ≤ M → P M from (Conjectures.LonelyRunner.GeneralRealToPrimitiveIntegerReduction hp).1
  intro M
  induction M using Nat.strong_induction_on with
  | ind M ih =>
    intro hM
    by_cases he : M = 2
    · subst M
      intro w _ hw _
      refine ⟨1 / (2 * (w 0 : ℝ)), by have := hw 0; positivity, ?_⟩
      intro j
      have hj : j = 0 := by apply Fin.ext; have := j.isLt; simp only [Fin.val_zero]; omega
      have hw' : 0 < (w 0 : ℝ) := by exact_mod_cast hw 0
      have he : (w 0 : ℝ) * (1 / (2 * (w 0 : ℝ))) = 1/2 := by field_simp
      rw [hj, he]
      dsimp only [ρ]
      rw [Int.fract_eq_self.mpr (by norm_num : (0:ℝ) ≤ 1/2 ∧ (1:ℝ)/2 < 1)]
      norm_num
    obtain _|n := M
    · omega
    have hn : 2 ≤ n := by omega
    let N := n + 1
    intro w hw hp hg
    change ∃ t : ℝ, 0 < t ∧ ∀ j : Fin n, 1 / (N : ℝ) ≤ ρ ((w j : ℝ) * t)
    by_contra hf
    have hprev : ∀ L : ℕ, 2 ≤ L → L ≤ n → P L :=
      fun L hL hLn => ih L (by omega) hL
    have ht := Conjectures.LonelyRunner.GeneralTentFourierHeightBound n hn hprev w hw hp hg hf
    have hl := Conjectures.LonelyRunner.GeneralLacunaryAndPrejumpEliminations n hn w hw hp
    apply hf
    refine core n hn w hw hp hg ?_ ?_ ?_ ht.1 ht.2
    · by_contra! he'
      apply hf
      exact hl.1 (fun i j hij => he' i j hij)
    · intro D hD hD' hmod
      have hx : ¬ (D ≤ N ∨ ∃ b : ℕ, 0 < b ∧ b < D ∧ Nat.Coprime b D ∧
            ∀ i : Fin n, w i % D ≠ b ∧ w i % D ≠ D - b) := by
        intro h
        obtain ⟨a, ha, _, _, hgood⟩ :=
          (Conjectures.LonelyRunner.ReducedDenominatorTest N D hM hD hD' w hp).mpr ⟨hmod, h⟩
        have hd : 0 < D := by omega
        apply hf
        refine ⟨(a:ℝ)/D, by positivity, fun j => ?_⟩
        rw [← mul_div_assoc]
        exact hgood j
      refine ⟨lt_of_not_ge (fun h => hx (.inl h)), ?_⟩
      intro b hb hb' hco
      by_contra! hu
      exact hx (.inr ⟨b,hb,hb',hco,hu⟩)
    · intro p a l hmax _ h1 h2 h0 ha m
      by_contra! hb
      exact hf (hl.2.2 p a l hmax h1 h2 h0 ha (fun j hj => hb j hj))
