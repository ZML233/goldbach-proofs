import Mathlib

namespace Conjectures.Bsd.ClosureContinuousSubmodularMinimizerExistsCompleteLatticeAux

private def chain {L : Type*} [SemilatticeSup L] (x : ℕ → L) : ℕ → ℕ → L
  | 0, n => x n
  | k + 1, n => x n ⊔ chain x k (n + 1)

private lemma chain_mono_step {L : Type*} [SemilatticeSup L] (x : ℕ → L) :
    ∀ k n, chain x k n ≤ chain x (k + 1) n
  | 0, _ => le_sup_left
  | k + 1, n => sup_le_sup_left (chain_mono_step x k (n + 1)) (x n)

end Conjectures.Bsd.ClosureContinuousSubmodularMinimizerExistsCompleteLatticeAux

open Conjectures.Bsd.ClosureContinuousSubmodularMinimizerExistsCompleteLatticeAux in
theorem Conjectures.Bsd.ClosureContinuousSubmodularMinimizerExistsCompleteLattice : (by classical exact ∀ {L : Type*} [CompleteLattice L] [TopologicalSpace L] [SupConvergenceClass L] [InfConvergenceClass L] (f : L → ℝ), (∀ x y, f (x ⊓ y) + f (x ⊔ y) ≤ f x + f y) → Continuous f → ∀ (I : NonemptyInterval L), BddBelow (f '' (I : Set L)) → ∃ x ∈ I, ∀ y ∈ I, f x ≤ f y) := by
  classical
  intro L _ _ _ _ f hsub hf I hbdd
  let a : ℝ := sInf (f '' (I : Set L))
  have hne : (f '' (I : Set L)).Nonempty := ⟨f I.fst, I.fst, ⟨le_rfl, I.fst_le_snd⟩, rfl⟩
  have ha_le : ∀ w ∈ I, a ≤ f w := fun w hw => csInf_le hbdd ⟨w, hw, rfl⟩
  have hex : ∀ n : ℕ, ∃ x ∈ I, f x ≤ a + (1 / 2 : ℝ) ^ (n + 1) := by
    intro n
    have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ (n + 1) := by positivity
    obtain ⟨v, ⟨x, hxI, rfl⟩, hv⟩ :=
      exists_lt_of_csInf_lt hne (show a < a + (1 / 2 : ℝ) ^ (n + 1) by linarith)
    exact ⟨x, hxI, le_of_lt hv⟩
  choose x hxI hx_le using hex
  have hchain_mem : ∀ k n, chain x k n ∈ I := by
    intro k
    induction k with
    | zero => exact hxI
    | succ k ih =>
      intro n
      have h1 := hxI n
      have h2 := ih (n + 1)
      exact ⟨le_trans h1.1 le_sup_left, sup_le h1.2 h2.2⟩
  have hchain_le : ∀ k n, f (chain x k n) ≤ a + (1 / 2 : ℝ) ^ n := by
    intro k
    induction k with
    | zero =>
      intro n
      have h1 := hx_le n
      have hpow : (1 / 2 : ℝ) ^ (n + 1) ≤ (1 / 2 : ℝ) ^ n := by
        rw [pow_succ]
        have hnn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ n := by positivity
        linarith
      change f (x n) ≤ a + (1 / 2 : ℝ) ^ n
      linarith
    | succ k ih =>
      intro n
      have h1 := hxI n
      have h2 := hchain_mem k (n + 1)
      have hinf_mem : x n ⊓ chain x k (n + 1) ∈ I :=
        ⟨le_inf h1.1 h2.1, le_trans inf_le_left h1.2⟩
      have hinf_ge : a ≤ f (x n ⊓ chain x k (n + 1)) := ha_le _ hinf_mem
      have hsm := hsub (x n) (chain x k (n + 1))
      have hxn := hx_le n
      have hzk := ih (n + 1)
      have hsum : (1 / 2 : ℝ) ^ (n + 1) + (1 / 2 : ℝ) ^ (n + 1) = (1 / 2 : ℝ) ^ n := by
        rw [pow_succ]
        ring
      change f (x n ⊔ chain x k (n + 1)) ≤ a + (1 / 2 : ℝ) ^ n
      linarith
  let y : ℕ → L := fun n => ⨆ k, chain x k n
  have hy_mem : ∀ n, y n ∈ I := by
    intro n
    exact ⟨le_trans (hxI n).1 (le_iSup (fun k => chain x k n) 0),
      iSup_le fun k => (hchain_mem k n).2⟩
  have hy_anti : Antitone y := by
    refine antitone_nat_of_succ_le ?_
    intro n
    refine iSup_le ?_
    intro k
    exact le_trans le_sup_right (le_iSup (fun j => chain x j n) (k + 1))
  have hy_le : ∀ n, f (y n) ≤ a + (1 / 2 : ℝ) ^ n := by
    intro n
    have hmono : Monotone (fun k => chain x k n) :=
      monotone_nat_of_le_succ fun k => chain_mono_step x k n
    have htend : Filter.Tendsto (fun k => f (chain x k n)) Filter.atTop (nhds (f (y n))) :=
      hf.continuousAt.tendsto.comp (tendsto_atTop_iSup hmono)
    exact le_of_tendsto htend (Filter.Eventually.of_forall fun k => hchain_le k n)
  let xStar : L := ⨅ n, y n
  have hxStar_mem : xStar ∈ I :=
    ⟨le_iInf fun n => (hy_mem n).1, le_trans (iInf_le y 0) (hy_mem 0).2⟩
  have hxStar_le : f xStar ≤ a := by
    have htend1 : Filter.Tendsto (fun n => f (y n)) Filter.atTop (nhds (f xStar)) :=
      hf.continuousAt.tendsto.comp (tendsto_atTop_iInf hy_anti)
    have htend2 : Filter.Tendsto (fun n : ℕ => a + (1 / 2 : ℝ) ^ n) Filter.atTop (nhds (a + 0)) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_add a
    have hle := le_of_tendsto_of_tendsto htend1 htend2 (Filter.Eventually.of_forall hy_le)
    linarith
  exact ⟨xStar, hxStar_mem, fun w hw => le_trans hxStar_le (ha_le w hw)⟩
