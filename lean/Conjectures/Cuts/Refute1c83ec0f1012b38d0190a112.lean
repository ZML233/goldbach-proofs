import Conjectures.Cuts.Refute1c83ec0f1012b38d0190a112.BaseRingAndMonic
import Conjectures.Cuts.Refute1c83ec0f1012b38d0190a112.GradedRingB
import Conjectures.Cuts.Refute1c83ec0f1012b38d0190a112.DeltaMultiplier
import Conjectures.Cuts.Refute1c83ec0f1012b38d0190a112.FrobeniusMaps
import Conjectures.Cuts.Refute1c83ec0f1012b38d0190a112.GenericContainment
import Mathlib.RingTheory.Filtration

/-!
# Counterexample to Localization of Weak F-Regularity in Characteristic 2

Refutes `Conjectures.MathEncyclopedia.WeakFRegularLocalization` (`L-math-encyclopedia-weak-f-regular-localization`)
in characteristic `p = 2` via a 4-dimensional Noetherian local domain `R` (`CharP R 2`) in which every ideal
is tightly closed (`F R`), whereas in the single-element localization `Rt = Localization (Submonoid.powers tR)`
the ideal `IRt` satisfies `X_Rt ^ 2 ∈ (IRt)^* \ IRt` (`¬ F Rt`).

Mathematical attribution: construction adapted from Claude Fable 5.2, ChatGPT-6 Pro, GPT-6.2 Astra,
GPT-6.3 Astra, and Tomoya Kobayashi, Weakly F-regular local domains that are not strongly F-regular
(Dec 2026), English TeX sources licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/).
This formalization is an original characteristic-2 implementation written directly from the
mathematical paper.
-/

namespace Conjectures.Cuts.Refute1c83ec0f1012b38d0190a112

private lemma R_weakly_F_regular :
    ∀ (I : Ideal R) (x : R),
      (∃ c : R, (∀ P ∈ minimalPrimes R, c ∉ P) ∧ ∀ᶠ e : ℕ in Filter.atTop,
        c * x ^ (2 ^ e) ∈ Ideal.span ((fun a : R => a ^ (2 ^ e)) '' (I : Set R))) → x ∈ I := by
  intro I x ⟨c, hc_min, hevent⟩
  have hbot : (⊥ : Ideal R) ∈ minimalPrimes R := by
    rw [IsDomain.minimalPrimes_eq_singleton_bot]
    exact Set.mem_singleton _
  have hc_ne : c ≠ 0 := by
    intro h0
    exact hc_min ⊥ hbot (h0.symm ▸ Ideal.zero_mem ⊥)
  obtain ⟨ell, E, hell, hdelta⟩ := delta_multiplier_reduction I x c hc_ne hevent
  have hsup : ∀ M : ℕ, 1 ≤ M → x ∈ I ⊔ Ideal.span {tR ^ M} :=
    mem_sup_span_tR_pow_of_delta_tight I x ell E hell hdelta
  have hmk_mem : Ideal.Quotient.mk I x ∈
      ⨅ M : ℕ, (Ideal.span ({tR} : Set R) ^ M) • (⊤ : Submodule R (R ⧸ I)) := by
    rw [Submodule.mem_iInf]
    intro M
    by_cases hM : M = 0
    · subst hM
      simp [pow_zero]
    · have hM1 : 1 ≤ M := Nat.pos_of_ne_zero hM
      have hxM : x ∈ I ⊔ Ideal.span {tR ^ M} := hsup M hM1
      rw [Submodule.mem_sup] at hxM
      obtain ⟨a, haI, b, hb, hab⟩ := hxM
      rw [Ideal.mem_span_singleton] at hb
      obtain ⟨r, rfl⟩ := hb
      have hmk : Ideal.Quotient.mk I x = (tR ^ M) • Ideal.Quotient.mk I r := by
        rw [← hab, map_add, Ideal.Quotient.eq_zero_iff_mem.mpr haI, zero_add]
        change Ideal.Quotient.mk I (tR ^ M * r) = Ideal.Quotient.mk I (tR ^ M) * Ideal.Quotient.mk I r
        exact map_mul _ _ _
      rw [hmk]
      exact Submodule.smul_mem_smul
        (Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_singleton tR)) M) Submodule.mem_top
  have hinf : (⨅ M : ℕ, (Ideal.span ({tR} : Set R) ^ M) • (⊤ : Submodule R (R ⧸ I))) = ⊥ :=
    Ideal.iInf_pow_smul_eq_bot_of_isLocalRing (Ideal.span {tR}) span_tR_ne_top
  rw [hinf, Submodule.mem_bot] at hmk_mem
  exact Ideal.Quotient.eq_zero_iff_mem.mp hmk_mem

private lemma not_Rt_weakly_F_regular :
    ¬ (∀ (I : Ideal Rt) (x : Rt),
      (∃ c : Rt, (∀ P ∈ minimalPrimes Rt, c ∉ P) ∧ ∀ᶠ e : ℕ in Filter.atTop,
        c * x ^ (2 ^ e) ∈ Ideal.span ((fun a : Rt => a ^ (2 ^ e)) '' (I : Set Rt))) → x ∈ I) := by
  intro hF
  have hx : X_Rt ^ 2 ∈ IRt :=
    hF IRt (X_Rt ^ 2) ⟨delta_Rt, delta_Rt_notMem_minimalPrimes,
      Filter.Eventually.of_forall delta_Rt_mul_X_sq_pow_mem_IRt_frob⟩
  exact X_Rt_sq_notMem_IRt hx

end Conjectures.Cuts.Refute1c83ec0f1012b38d0190a112

theorem Conjectures.Cuts.Refute1c83ec0f1012b38d0190a112 : ¬ (by
  classical
  exact
    ∀ (p : ℕ) [Fact p.Prime] (R : Type) [CommRing R] [IsNoetherianRing R] [CharP R p] (S : Submonoid R),
     let F := fun (A : Type) [CommRing A] => ∀ (I : Ideal A) (x : A),
      (∃ c : A, (∀ P ∈ minimalPrimes A, c ∉ P) ∧ ∀ᶠ e : ℕ in Filter.atTop,
        c*x^(p^e) ∈ Ideal.span ((fun a : A => a^(p^e)) '' (I : Set A))) → x ∈ I
     F R → F (Localization S)) := by
  intro h
  have hRt := @h 2 Conjectures.Cuts.Refute1c83ec0f1012b38d0190a112.instFactPrime2
    Conjectures.Cuts.Refute1c83ec0f1012b38d0190a112.R
    inferInstance inferInstance inferInstance
    Conjectures.Cuts.Refute1c83ec0f1012b38d0190a112.Sloc
    Conjectures.Cuts.Refute1c83ec0f1012b38d0190a112.R_weakly_F_regular
  exact Conjectures.Cuts.Refute1c83ec0f1012b38d0190a112.not_Rt_weakly_F_regular hRt
