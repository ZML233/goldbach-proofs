import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.PrimeFin

theorem Conjectures.Goldbach.FerrNextTentPrincipalDivisorLoss : (by
  classical
  exact ∀ (N : ℕ) [NeZero N], 4 ≤ N → Even N →
    let W := fun k : ℕ => ((min k (N-k) : ℕ) : ℝ) / (N:ℝ)
    let P := fun k : ℕ => if k.Prime then Real.log (k:ℝ) else 0
    let F := fun (w : ℕ → ℝ) (χ : DirichletCharacter ℂ N) => ∑ a : (ZMod N)ˣ, (((W (a : ZMod N).val * w (a : ZMod N).val : ℝ) : ℂ) * χ (a : ZMod N))
    F P 1 + ((∑ p ∈ N.primeFactors, W p * Real.log (p:ℝ) : ℝ) : ℂ) = ((∑ k ∈ Finset.range N, W k * P k : ℝ) : ℂ)) := by
  classical
  intro N _ hn he W P F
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
  have first : F P 1 = ((∑ k ∈ U, W k * P k : ℝ) : ℂ) := by
    simp only [F, MulChar.one_apply_coe, mul_one, Complex.ofReal_sum]
    exact units (fun k => ((W k * P k : ℝ) : ℂ))
  let D := (Finset.range N).filter (fun k : ℕ => ¬ IsUnit (k : ZMod N))
  have fibers : D.filter Nat.Prime = N.primeFactors := by
    ext k
    simp only [D, Finset.mem_filter, Finset.mem_range, ZMod.isUnit_iff_coprime,
      Nat.mem_primeFactors]
    constructor
    · rintro ⟨⟨_,hc⟩, hp⟩
      exact ⟨hp, Classical.byContradiction fun nd => hc (hp.coprime_iff_not_dvd.mpr nd), NeZero.ne _⟩
    · rintro ⟨hp,hdiv,_⟩
      have lt : k < N := by
        refine lt_of_le_of_ne (Nat.le_of_dvd (by omega) hdiv) ?_
        intro ek
        have e2 := hp.even_iff.mp (ek.symm ▸ he)
        omega
      exact ⟨⟨lt, fun hc => hp.coprime_iff_not_dvd.mp hc hdiv⟩,hp⟩
  have second : (∑ p ∈ N.primeFactors, W p * Real.log (p:ℝ)) = ∑ k ∈ D, W k * P k := by
    rw [← fibers, Finset.sum_filter]
    exact Finset.sum_congr rfl fun k _ => by simp only [P, mul_ite, mul_zero]
  rw [first, second, ← Complex.ofReal_add]
  exact congrArg Complex.ofReal (Finset.sum_filter_add_sum_filter_not
    (Finset.range N) (fun k : ℕ => IsUnit (k : ZMod N)) (fun k => W k * P k))

