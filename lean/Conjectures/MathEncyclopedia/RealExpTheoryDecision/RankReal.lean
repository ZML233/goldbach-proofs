import Mathlib
import Conjectures.MathEncyclopedia.RealExpTheoryDecision.GeneralWitnessDC
import Conjectures.MathEncyclopedia.RealExpTheoryDecision.Implicit
import Conjectures.MathEncyclopedia.RealExpTheoryDecision.OrderedPoly
import Conjectures.MathEncyclopedia.RealExpTheoryDecision.PolynomialBack
import Conjectures.MathEncyclopedia.RealExpTheoryDecision.RankExclusion
import Conjectures.MathEncyclopedia.RealExpTheoryDecision.RankValues

/- SPDX-License-Identifier: Apache-2.0
Adapted from Evan Sinclair Smith's formalization with OpenAI Codex.
https://github.com/evnsnclr/tarski-exponential/tree/1c54b50c1ae46677805bd24dca0f8018a317d6cc
Changes for v4.36.0 and Goldbach include regrouping modules, imports,
visibility, API updates, and explicit proofs and instances.
See Reduction for attribution and the Apache 2.0 license link.
-/

-- RankTaylor.lean
section
noncomputable section
namespace TarskiDC.Rank
open FirstOrder FirstOrder.Language OMA.TarskiH3 Filter Topology TarskiDC.Reg

variable {N : Type} [Field N] [LinearOrder N] [IsOrderedRing N]

def tail (e : N → N) (n : ℕ) (x : N) : N :=
  e x - ∑ k ∈ Finset.range n, x ^ k / (k.factorial : N)

omit [LinearOrder N] [IsOrderedRing N] in
theorem tail_step (e : N → N) (n : ℕ) (x : N) :
    tail e (n+1) x = tail e n x - x^n / (n.factorial : N) := by
  rw [tail, tail, Finset.sum_range_succ, sub_add_eq_sub_sub]

omit [IsOrderedRing N] in
theorem tail_zero {e : N → N} (he : ExpLaws e) (n : ℕ) : tail e (n+1) 0 = 0 := by
  induction n with
  | zero => simp [tail, he.zero]
  | succ n ih => rw [tail_step, ih]; simp

section Derivatives
variable [TopologicalSpace N] [OrderTopology N]

private theorem power_slope (x : N) (n : ℕ) :
    ∃ h : N → N, ContinuousAt h x ∧ h x = ((n+1 : ℕ) : N) * x ^ n ∧
      ∀ y : N, y ^ (n+1) - x ^ (n+1) = h y * (y-x) := by
  induction n with
  | zero => exact ⟨fun _ => 1, continuousAt_const, by simp, by simp⟩
  | succ n ih =>
    obtain ⟨h, hc, hx, hs⟩ := ih
    refine ⟨fun y => x ^ (n+1) + y * h y, continuousAt_const.add
      (continuousAt_id.mul hc), ?_, ?_⟩
    · dsimp only
      simp only [hx, Nat.cast_succ, pow_succ]
      ring
    · intro y
      rw [pow_succ y (n+1), pow_succ x (n+1), add_mul, mul_assoc y, ← hs]
      ring

private theorem tail_slope {e : N → N} (he : ExpLaws e) (x : N) (n : ℕ) :
    ∃ h : N → N, ContinuousAt h x ∧ h x = tail e n x ∧
      ∀ y : N, tail e (n+1) y - tail e (n+1) x = h y * (y-x) := by
  induction n with
  | zero =>
    refine ⟨fun y => Reg.slope e (y,x), ?_, ?_, ?_⟩
    · exact (slope_cont he).continuousAt.comp (f := fun y : N => (y, x))
        (continuousAt_id.prodMk continuousAt_const)
    · simp [Reg.slope, tail]
    · intro y
      rw [slope_diff]
      simp [tail]
  | succ n ih =>
    obtain ⟨a, ha, hax, has⟩ := ih
    obtain ⟨b, hb, hbx, hbs⟩ := power_slope x n
    refine ⟨fun y => a y - b y / ((n+1).factorial : N), ha.sub (hb.div_const _), ?_, ?_⟩
    · dsimp only
      rw [hax, hbx, tail_step, Nat.factorial_succ, Nat.cast_mul,
        mul_div_mul_left _ _ (by positivity : ((n+1 : ℕ) : N) ≠ 0)]
    · intro y
      rw [tail_step e (n+1) y, tail_step e (n+1) x, sub_sub_sub_comm,
        has, ← sub_div, hbs]
      ring

theorem tail_deriv {e : N → N} (he : ExpLaws e) (x : N) (n : ℕ) :
    Deriv (tail e (n+1)) x (tail e n x) := by
  obtain ⟨a, ha, hx, hs⟩ := tail_slope he x n
  rw [← hx]
  exact deriv_of_secant ha (Filter.Eventually.of_forall hs)

end Derivatives

variable [L.Structure N]

omit [IsOrderedRing N] in
theorem tail_def (ha : Agrees N) (n : ℕ) : Unary (tail (E : N → N) n) := by
  have hp (k : ℕ) : Defs.Td (fun v : Fin 1 → N => (v 0)^k) := by
    induction k with
    | zero => simpa only [pow_zero] using (Defs.const (α := Fin 1) (1 : N))
    | succ k ih => simp_rw [pow_succ]; exact Defs.mul ha ih (Defs.var 0)
  have h : Defs.Td (fun v : Fin 1 → N => tail E n (v 0)) := by
    unfold tail
    apply Defs.sub ha (Defs.exp (Defs.var 0))
    refine Defs.sum ha (u := fun (v : Fin 1 → N) k => (v 0)^k / (k.factorial : N))
      (Finset.range n) ?_
    intro i
    simp only [div_eq_mul_inv]
    exact Defs.mul ha (hp i) (Defs.const _)
  exact Set.TermDefinable.definable_tupleGraph _ _ h

theorem taylor_bound (ha : Agrees N) (dc : DC N) (he : ExpLaws (E : N → N))
    (n : ℕ) (x : N) (hx : |x| ≤ 1) :
    |E x - ∑ k ∈ Finset.range (n+1), x ^ k / (k.factorial : N)| ≤ 4 * |x| ^ (n+1) := by
  let : TopologicalSpace N := Preorder.topology N
  let : OrderTopology N := ⟨rfl⟩
  have h (m : ℕ) : ∀ y : N, |y| ≤ 1 → |tail E m y| ≤ 4 * |y| ^ m := by
    induction m with
    | zero =>
      intro y hy
      simp only [tail, Finset.range_zero, Finset.sum_empty, sub_zero,
        abs_of_pos (he.pos y), pow_zero, mul_one]
      exact (he.inc.monotone ((le_abs_self _).trans hy)).trans he.at_one
    | succ m ih =>
      intro y hy
      by_cases hy' : y = 0
      · subst y
        rw [tail_zero he, abs_zero]
        positivity
      obtain ⟨z, hz, hz'⟩ := mean_zero (ScalarRules.ofDC ha dc)
        (g := tail E (m+1)) (dg := tail E m) (tail_def ha (m+1)) (tail_zero he m)
        (abs_pos.mpr hy') (fun t _ => tail_deriv he t m) y
          ⟨neg_abs_le _, le_abs_self _⟩
      have hzy : |z| ≤ |y| := abs_le.mpr hz
      rw [hz', abs_mul, pow_succ, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right ((ih z (hzy.trans hy)).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hzy m) (by norm_num)))
        (abs_nonneg _)
  exact h (n+1) x hx

end TarskiDC.Rank
end
end

-- RankLower.lean
section
noncomputable section
namespace TarskiDC.Rank
open FirstOrder FirstOrder.Language OMA.TarskiH3
variable {M N : Type} [Field M] [LinearOrder M] [IsOrderedRing M]
    [Field N] [LinearOrder N] [IsOrderedRing N] [Algebra M N] [L.Structure N]

theorem valuation_taylor (K : IntermediateField M N) (ha : Agrees N) (dc : DC N)
    (he : ExpLaws (E : N → N)) {x y : K} (hx : Tiny M (K.val x))
    (hy : K.val y = E (K.val x)) :
    Level.Taylor (ring K).valuation x y := by
  have hx' : |K.val x| ≤ 1 := by simpa using (hx 1 one_pos).le
  have bounded (u : N) (hu : |u| ≤ 1) : Hull M (E u) := by
    refine ⟨4, ?_⟩
    rw [abs_of_pos (he.pos u), map_ofNat]
    exact (he.inc.monotone ((le_abs_self _).trans hu)).trans he.at_one
  constructor
  · apply valuation_eq_one K
    · intro h
      have hne := (he.pos (K.val x)).ne'
      apply hne
      rw [← hy, h, map_zero]
    · rw [hy]
      exact bounded _ hx'
    · rw [hy, ← he.inverse]
      exact bounded _ (by rwa [abs_neg])
  · intro n
    rw [← map_pow]
    apply valuation_le_of_scale K
    rw [map_sub, hy, map_sum, map_pow, abs_pow]
    simp only [map_div₀, map_pow, map_natCast]
    exact taylor_bound ha dc he n (K.val x) hx'

theorem lower_of_finite (bound : Level.FiniteBound) (ha : Agrees N) (dc : DC N) :
    LowerBound M N E := by
  intro he hf K _ ι κ _ _ a t haK heaK hsmall hind htK htne hsep
  let A (i : ι) : K := ⟨a i, haK i⟩
  let T (j : κ) : K := ⟨t j, htK j⟩
  have hA (c : ι → ℤ) : K.val (∑ i, c i • A i) = lin a c := by
    rw [map_sum]
    simp only [map_zsmul]
    rfl
  have hT (c : κ → ℤ) : K.val (∏ j, T j ^ c j) = ∏ j, t j ^ c j := by
    rw [map_prod]
    simp only [map_zpow₀]
    rfl
  refine bound (ring K) (valuation_base K hf) (trdeg_lt_aleph0 M K) A T ?_ ?_ ?_ ?_
  · intro c hc
    apply hind c
    change lin a c = 0
    rw [← hA, hc, map_zero]
  · intro c
    have hs : Tiny M (K.val (∑ i, c i • A i)) := by
      rw [hA]
      exact tiny_lin hf hsmall c
    refine ⟨valuation_tiny K hf hs, ⟨E (lin a c), exp_lin_mem he K heaK c⟩,
      valuation_taylor K ha dc he hs ?_⟩
    rw [hA]
    rfl
  · intro j h
    exact htne j ((congrArg K.val h).trans (map_zero K.val))
  · intro c hc
    apply hsep c
    · rw [← hT, ← valuation_le_one K]
      exact hc.le
    · rw [← hT]
      exact valuation_inverse_bound K hc

end TarskiDC.Rank
end
end

-- RankReal.lean
section
noncomputable section
namespace TarskiDC.Rank
open FirstOrder FirstOrder.Language OMA.TarskiH3 TarskiDC.Reg ArchimedeanClass

variable {M N : Type} [Field N] [LinearOrder N] [IsOrderedRing N] {n : ℕ}

section Real
variable [Algebra ℝ N] (hf : StrictMono (algebraMap ℝ N))

include hf in
theorem hull_real {u : N} (hu : Hull ℝ u) : 0 ≤ mk u := by
  let f : ℝ →+*o N := { algebraMap ℝ N with monotone' := hf.monotone }
  obtain ⟨r, hr⟩ := hu
  have h : |u| ≤ |f r| := hr.trans (le_abs_self _)
  exact (mk_map_nonneg_of_archimedean f r).trans (mk_le_mk_of_abs h)

include hf in
theorem real_standard_forms (s : Fin n → Bool) (x : Fin n → N) : StandardForms ℝ s x := by
  let f : ℝ →+*o N := { algebraMap ℝ N with monotone' := hf.monotone }
  intro ι _ b _ c h
  refine ⟨stdPart (lin (x ∘ b) c), ?_⟩
  intro r hr
  exact lt_of_pos_of_archimedean f (by
    rw [mk_abs]
    exact mk_sub_stdPart_pos f (hull_real hf h)) hr

end Real

variable [L.Structure N]

theorem bounded_of_finite [Field M] [LinearOrder M] [IsOrderedRing M] [Algebra M N]
    (bound : Level.FiniteBound) (ha : Agrees N) (hn : N ⊨ dcTheory)
    (hf : StrictMono (algebraMap M N)) (e₀ : M → M)
    (he₀ : ∀ r, algebraMap M N (e₀ r) = E (algebraMap M N r))
    (s : Fin n → Bool) (P : Fin n → Poly M n) (x : Fin n → N)
    (hc : ∀ i, Clean s (P i))
    (hz : ∀ i, ev (algebraMap M N) E (P i) x = 0)
    (hreg : (jac (algebraMap M N) E P x).det ≠ 0)
    (hstd : (∃ i, ¬ Hull M (x i)) → StandardForms M s x) :
    ∀ i, Hull M (x i) := by
  have he := exp_laws ha ((base_iff N).mp (Theory.model_union_iff.mp hn).1).1
  have dc := ((dc_model_iff N).mp hn).2
  exact regular_bounded (lower_of_finite bound ha dc) he hf e₀ he₀ s P x hc hz hreg hstd

theorem regular_finite (bound : Level.FiniteBound) : RegularFinite := by
  intro N _ _ _ _ ha hn f hf he n x hx i
  let : Algebra ℝ N := f.toAlgebra
  have hf' : StrictMono (algebraMap ℝ N) := hf
  obtain ⟨P, hz, hreg⟩ := hx
  apply hull_real hf'
  exact bounded_of_finite bound ha hn hf' Real.exp he (fun _ => true) P x
    (fun _ => clean_all _) hz hreg (fun _ => real_standard_forms hf' _ x) i

theorem no_escape (bound : Level.FiniteBound) : NoEscape :=
  regular_no_escape (regular_finite bound)

end TarskiDC.Rank
end
end
