import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

theorem Conjectures.Goldbach.FerrNextTentRieszDifference : (by
  classical
  exact ∀ (N : ℕ) [NeZero N], 4 ≤ N → Even N →
    let W := fun k : ℕ => ((min k (N-k) : ℕ) : ℝ) / (N:ℝ)
    let L := fun k : ℕ => ArithmeticFunction.vonMangoldt k
    let F := fun (w : ℕ → ℝ) (χ : DirichletCharacter ℂ N) => ∑ a : (ZMod N)ˣ, (((W (a : ZMod N).val * w (a : ZMod N).val : ℝ) : ℂ) * χ (a : ZMod N))
    ∀ χ : DirichletCharacter ℂ N,
    let R := fun x : ℝ => ∑ k ∈ Finset.range N, (((max 0 (1 - (k:ℝ)/x) * L k : ℝ) : ℂ) * χ (k : ZMod N))
    F L χ = R N - R ((N:ℝ)/2)) := by
  classical
  intro N _ hn _ W L F χ R
  let U := (Finset.range N).filter (fun (k : ℕ) => IsUnit (k : ZMod N))
  have units (g : ℕ → ℂ) : (∑ u : (ZMod N)ˣ, g (u : ZMod N).val) = ∑ k ∈ U, g k := by
    apply Finset.sum_bij (fun (u : (ZMod N)ˣ) _ => (u : ZMod N).val)
    · intro u _
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (ZMod.val_lt _), ?_⟩
      rw [ZMod.natCast_zmod_val]
      exact u.isUnit
    · exact fun u _ v _ e => Units.ext (ZMod.val_injective _ e)
    · intro k hk
      obtain ⟨hk,hu⟩ := Finset.mem_filter.mp hk
      refine ⟨hu.unit, Finset.mem_univ _, ?_⟩
      exact ZMod.val_natCast_of_lt (Finset.mem_range.mp hk)
    · exact fun _ _ => rfl
  have expand (w : ℕ → ℝ) (χ : DirichletCharacter ℂ N) :
      F w χ = ∑ k ∈ Finset.range N, ((W k * w k : ℝ) : ℂ) * χ (k : ZMod N) := by
    let g (k : ℕ) := ((W k * w k : ℝ) : ℂ) * χ (k : ZMod N)
    calc
      F w χ = ∑ u : (ZMod N)ˣ, g (u : ZMod N).val := by
        simp only [F, g, ZMod.natCast_zmod_val]
      _ = ∑ k ∈ U, g k := units g
      _ = ∑ k ∈ Finset.range N, g k := by
        apply Finset.sum_subset (Finset.filter_subset _ _)
        intro k hk hu
        have non : ¬ IsUnit (k : ZMod N) := fun he => hu (Finset.mem_filter.mpr ⟨hk,he⟩)
        simp only [g, MulChar.map_nonunit χ non, mul_zero]
  have hn0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have tent (k : ℕ) (hk : k < N) :
      W k = max 0 (1 - (k:ℝ)/N) - max 0 (1 - (k:ℝ)/((N:ℝ)/2)) := by
    have hkr : (k : ℝ) ≤ N := by exact_mod_cast hk.le
    rw [max_eq_right (sub_nonneg.mpr ((div_le_one hn0).mpr hkr))]
    dsimp [W]
    by_cases h : k ≤ N-k
    · have le : (k : ℝ) ≤ (N:ℝ)/2 := by
        rw [le_div_iff₀ (by norm_num : (0:ℝ)<2)]
        exact_mod_cast (show k*2 ≤ N by omega)
      rw [min_eq_left h, max_eq_right (sub_nonneg.mpr ((div_le_one (half_pos hn0)).mpr le))]
      field_simp
      ring
    · have le : (N:ℝ)/2 ≤ (k : ℝ) := by
        rw [div_le_iff₀ (by norm_num : (0:ℝ)<2)]
        exact_mod_cast (show N ≤ k*2 by omega)
      rw [min_eq_right (le_of_not_ge h), Nat.cast_sub hk.le,
        max_eq_left (sub_nonpos.mpr ((one_le_div (half_pos hn0)).mpr le)), sub_zero]
      field_simp
  rw [expand]
  unfold R
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [tent k (Finset.mem_range.mp hk), sub_mul, Complex.ofReal_sub, sub_mul]

