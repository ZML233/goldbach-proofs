import Mathlib
import Conjectures.MathEncyclopedia.RealExpTheoryDecision.OrderedPoly
import Conjectures.MathEncyclopedia.RealExpTheoryDecision.RankValues
import Conjectures.MathEncyclopedia.RealExpTheoryDecision.TopLevel

/- SPDX-License-Identifier: Apache-2.0
Adapted from Evan Sinclair Smith's formalization with OpenAI Codex.
https://github.com/evnsnclr/tarski-exponential/tree/1c54b50c1ae46677805bd24dca0f8018a317d6cc
Changes for v4.36.0 and Goldbach include regrouping modules, imports,
visibility, API updates, and explicit proofs and instances.
See Reduction for attribution and the Apache 2.0 license link.
-/

-- RankValuation.lean
section
noncomputable section
namespace TarskiDC.Rank
variable {M N : Type} [Field M] [Field N] [LinearOrder N] [IsOrderedRing N]
    [Algebra M N]

theorem hull_mul {x y : N} (hx : Hull M x) (hy : Hull M y) : Hull M (x*y) := by
  obtain ⟨a, ha⟩ := hx
  obtain ⟨b, hb⟩ := hy
  refine ⟨a*b, ?_⟩
  rw [map_mul, abs_mul]
  exact mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)

def ring (K : IntermediateField M N) : ValuationSubring K := {
  carrier := {x : K | Hull M (K.val x)}
  zero_mem' := ⟨0, by simp⟩
  one_mem' := ⟨1, by simp⟩, add_mem' := by
    intro a b ha hb
    change Hull M (K.val (a+b))
    rw [map_add]
    exact (hullModule M N).add_mem ha hb
  mul_mem' := by
    intro a b ha hb
    change Hull M (K.val (a*b))
    rw [map_mul]
    exact hull_mul ha hb
  neg_mem' := by
    intro a ha
    change Hull M (K.val (-a))
    rw [map_neg]
    exact (hullModule M N).neg_mem ha
  mem_or_inv_mem' := by
    intro x
    change Hull M (K.val x) ∨ Hull M (K.val x⁻¹)
    rcases le_total |K.val x| 1 with h|h
    · exact Or.inl ⟨1, by rw [map_one]; exact h⟩
    · refine Or.inr ⟨1, ?_⟩
      rw [map_inv₀, abs_inv, map_one]
      exact inv_le_one_of_one_le₀ h }

variable (K : IntermediateField M N)

theorem valuation_le_one (x : K) : (ring K).valuation x ≤ 1 ↔ Hull M (K.val x) :=
  (ring K).valuation_le_one_iff x

theorem valuation_eq_one {x : K} (hx : x ≠ 0) (h : Hull M (K.val x))
    (h' : Hull M (K.val x)⁻¹) : (ring K).valuation x = 1 := by
  apply le_antisymm ((valuation_le_one K _).mpr h)
  rw [← (ring K).valuation.map_one]
  apply ((ring K).valuation_le_iff _ _).mpr
  refine ⟨⟨x⁻¹, ?_⟩, inv_mul_cancel₀ hx⟩
  change Hull M (K.val x⁻¹)
  rw [map_inv₀]
  exact h'

theorem valuation_inverse_bound {x : K} (hx : (ring K).valuation x = 1) :
    Hull M (K.val x)⁻¹ := by
  rw [← map_inv₀, ← valuation_le_one K, map_inv₀, hx, inv_one]

theorem valuation_le_of_scale {x y : K} (h : |K.val x| ≤ 4 * |K.val y|) :
    (ring K).valuation x ≤ (ring K).valuation y := by
  by_cases hy : y = 0
  · rw [hy, map_zero, abs_zero, mul_zero] at h
    have hx : x = 0 := K.val.injective ((abs_nonpos_iff.mp h).trans (map_zero K.val).symm)
    rw [hx, hy]
  have hyp : 0 < |K.val y| := abs_pos.mpr ((map_ne_zero_iff K.val K.val.injective).mpr hy)
  apply ((ring K).valuation_le_iff _ _).mpr
  refine ⟨⟨x/y, ?_⟩, div_mul_cancel₀ _ hy⟩
  change Hull M (K.val (x/y))
  refine ⟨4, ?_⟩
  rw [map_div₀, abs_div, map_ofNat]
  exact (div_le_iff₀ hyp).mpr h

variable [LinearOrder M] [IsOrderedRing M] (hf : StrictMono (algebraMap M N))

include hf in
theorem hull_base (a : M) : Hull M (algebraMap M N a) := by
  rcases le_total 0 a with ha|ha
  · have h : 0 ≤ algebraMap M N a := by simpa using hf.monotone ha
    exact ⟨a, (abs_of_nonneg h).le⟩
  · have h : algebraMap M N a ≤ 0 := by simpa using hf.monotone ha
    exact ⟨-a, by rw [abs_of_nonpos h, map_neg]⟩

include hf in
theorem valuation_base : Level.Base M (ring K).valuation := by
  intro a ha
  apply valuation_eq_one K ((map_ne_zero_iff _ (algebraMap M K).injective).mpr ha)
  · rw [K.val.commutes]
    exact hull_base hf a
  · rw [K.val.commutes, ← map_inv₀]
    exact hull_base hf a⁻¹

include hf in
theorem valuation_tiny {x : K} (hx : Tiny M (K.val x)) : (ring K).valuation x < 1 := by
  have hle : (ring K).valuation x ≤ 1 :=
    (valuation_le_one K x).mpr ⟨1, (hx _ one_pos).le⟩
  refine hle.lt_of_ne ?_
  intro h
  have hn : x ≠ 0 := by intro e; rw [e, map_zero] at h; exact zero_ne_one h
  have hp : 0 < |K.val x| := abs_pos.mpr ((map_ne_zero_iff _ K.val.injective).mpr hn)
  obtain ⟨a, ha⟩ := valuation_inverse_bound K h
  rw [abs_inv] at ha
  have ha' : 0 < a := hf.lt_iff_lt.mp (by rw [map_zero]; exact (inv_pos.mpr hp).trans_le ha)
  have hlt := hx a⁻¹ (inv_pos.mpr ha')
  rw [map_inv₀] at hlt
  exact hlt.not_ge (by simpa using inv_anti₀ (inv_pos.mpr hp) ha)

def tinyModule (hf : StrictMono (algebraMap M N)) : Submodule ℤ N :=
  AddSubgroup.toIntSubmodule {
    carrier := {x : N | Tiny M x}
    zero_mem' := by
      intro a ha
      rw [abs_zero]
      simpa using hf ha
    neg_mem' := by
      intro x hx a ha
      rw [abs_neg]
      exact hx a ha, add_mem' := by
      intro x y hx hy a ha
      have h := add_lt_add (hx _ (half_pos ha)) (hy _ (half_pos ha))
      rw [← map_add, add_halves] at h
      exact (abs_add_le x y).trans_lt h
  }

include hf in
theorem tiny_lin {ι : Type} [Fintype ι] {x : ι → N} (hx : ∀ i, Tiny M (x i))
    (c : ι → ℤ) : Tiny M (lin x c) :=
  (tinyModule hf).sum_mem fun i _ => (tinyModule hf).smul_mem (c i) (hx i)

end TarskiDC.Rank
end
end

-- PolynomialBack.lean
section
noncomputable section
open FirstOrder FirstOrder.Language OMA.TarskiH3 Polynomial
namespace TarskiDC.Reg
variable {M K : Type} [Field M] [LinearOrder M] [IsOrderedRing M]
    [Field K] [LinearOrder K] [IsOrderedRing K]

theorem algebraic_hull [Algebra M K] (hf : StrictMono (algebraMap M K)) {x : K}
    (hx : IsAlgebraic M x) : Rank.Hull M x := by
  let D : IntermediateField M K := ⊤
  let b : D := ⟨x,IntermediateField.mem_top⟩
  have ha : IsAlgebraic M b := (isAlgebraic_algHom_iff D.val D.val.injective).mp hx
  let : (Rank.ring D).valuation.IsTrivialOn M := ⟨Rank.valuation_base D hf⟩
  change Rank.Hull M (D.val b)
  rw [← Rank.valuation_le_one]
  by_contra! hv
  have hb : b ≠ 0 := by rintro e; rw [e] at hv; simp at hv
  exact Valuation.transcendental_of_ne_one (v := (Rank.ring D).valuation) M b hb hv.ne' ha

variable [L.Structure M] [L.Structure K] (a : Agrees M) (dm : DC M) (b : Agrees K)
    (dk : DC K) [Algebra M K] (hf : StrictMono (algebraMap M K))

include a dm b dk hf in
theorem algebraic_range_poly (p : M[X]) (hp : p ≠ 0) (x : K)
    (hx : aeval x p = 0) : ∃ c : M, algebraMap M K c = x := by
  let : TopologicalSpace M := Preorder.topology M
  let : OrderTopology M := ⟨rfl⟩
  let : TopologicalSpace K := Preorder.topology K
  let : OrderTopology K := ⟨rfl⟩
  induction p using (measure (fun q : M[X] => q.natDegree)).wf.induction generalizing x with
  | h p ih =>
    let f := algebraMap M K
    by_cases hr : ∃ c, p.eval c = 0
    · obtain ⟨c,hc⟩ := hr
      obtain ⟨q,hq⟩ := dvd_iff_isRoot.mpr (show p.IsRoot c from hc)
      have hne : q ≠ 0 := fun e => hp (by rw [hq,e,mul_zero])
      have hlt : q.natDegree < p.natDegree := by
        rw [hq,(monic_X_sub_C c).natDegree_mul' hne,natDegree_X_sub_C]
        omega
      rw [hq,map_mul,map_sub,aeval_X,aeval_C,mul_eq_zero,sub_eq_zero] at hx
      exact hx.elim (fun h => ⟨c,h.symm⟩) (ih q hlt hne x)
    push Not at hr
    have hdeg : p.natDegree ≠ 0 := by
      intro he
      have heq := eq_C_of_natDegree_eq_zero he
      apply hp
      rw [heq,aeval_C] at hx
      have : p.coeff 0 = 0 := (algebraMap M K).injective (hx.trans (map_zero _).symm)
      rw [heq,this,map_zero]
    let q := C (p.eval 0) * p
    have hq (t) : 0 < q.eval t := by
      apply polynomial_positive a dm
      · simpa [q] using mul_self_pos.mpr (hr 0)
      · intro z
        simpa [q] using And.intro (hr 0) (hr z)
    have pos (c) : 0 < (q.map f).eval (f c) := by
      rw [eval_map_apply]
      simpa [f] using hf (hq c)
    obtain ⟨u,hu⟩ := algebraic_hull hf (x := x) ⟨p,hp,hx⟩
    have hu' : x ∈ Set.Icc (f (-u)) (f u) := by
      rw [map_neg]
      exact abs_le.mp hu
    have hqx : (q.map f).eval x = 0 := by
      rw [eval_map]
      change aeval x q = 0
      simp only [q,map_mul,hx,mul_zero]
    obtain ⟨z,hz,hder⟩ := polynomial_critical b dk _ (pos (-u)) (pos u) hu' hqx
    have hdz : aeval z p.derivative = 0 := by
      rw [derivative_map,show q = C (p.eval 0) * p from rfl,derivative_mul,
        derivative_C,zero_mul,zero_add,eval_map,eval₂_mul,eval₂_C] at hder
      exact (mul_eq_zero.mp hder).resolve_left ((map_ne_zero f).mpr (hr 0))
    obtain ⟨c,hc⟩ := ih p.derivative (natDegree_derivative_lt hdeg)
      (derivative_ne_zero.mpr hdeg) z hdz
    exact ((pos c).not_ge (by rwa [show f c = z from hc])).elim

include a dm b dk hf in
theorem algebraic_range {x : K} (hx : IsAlgebraic M x) :
    ∃ c : M, algebraMap M K c = x := by
  obtain ⟨p,hp,he⟩ := hx
  exact algebraic_range_poly a dm b dk hf p hp x he

end TarskiDC.Reg
end
end
