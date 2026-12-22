import Mathlib
import Conjectures.Erdos.P436.C08Direct
import Conjectures.Erdos.P436.C11Lift

-- SPDX-License-Identifier: Apache-2.0
/- Erdős 436 (ii). Regrouped for v4.36.0, with changes to instances, proofs and names.
Adapted from Brice Pouly, affine correlations, hexagon:2612.02133v2.
https://github.com/Vulkin-prog/affine-elliott-lean/tree/0ab1014590b54c25ad1ccee5bb29ad43281ac785
The Chowla components derive from Vlado Vojdanovski and Codex,
https://github.com/Vlado-V/ordinary-chowla/tree/eb022d3b81880c295389e55757edebb56e03eb8d
including the Goldbach port, Conjectures.Goldbach.ChowlaLiouvilleAllOrders,
https://github.com/CGandGameEngineLearner/goldbach-proofs/tree/cc0323672b6c821bdddce95702b9b6b2208d4e3c
Progression and lattice arguments by OpenAI and collaborators from
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1
All these sources are licensed under Apache-2.0. -/

-- Chowla.Paths.Labelled
/-! # Returning the stable-kernel iteration to the labelled graphs -/

noncomputable section
noncomputable section
open Finset
namespace Chowla.Paths

open Chowla.Lift

variable {α : Type*} [Fintype α] [DecidableEq α]
  {Y Q C ε t d b B e σ β : ℝ} {U W : Finset α} {V : ℕ → Finset α}
  {P : Finset ℕ} {X : α → ℝ} {E : Edges α}

/-- The geometric or frequency data can depend on the actual retained labels.
The hypothesis is one lift on an admissible graph with the current data.
The resulting data must persist on subgraphs. -/
theorem Stable.iterate_labelled
    (h : Stable (1/Y) C ε t d b B σ β (kernel Y P E) U W V)
    (hpos : Positions E X P Y Q) (hsym : Balanced E) (hP : 0 < P.card)
    (F : ℕ → Edges α → Prop) (h₀ : F 0 E) (hsub : ∀ ⦃i G H⦄, F i G → H ≤ G → F i H)
    (n : ℕ) (he : 0 ≤ e) (hn : n * e ≤ B)
    (lift : ∀ j < n, ∀ G : Edges α, G ≤ E → Balanced G → F j G → ∀ R,
      Design (1/Y) (kernel Y P G) (U \ R) (W \ R) (fun i => V i \ R)
        (t / 2) (d / 2) σ (β / 2) →
      ∃ H : Edges α, H ≤ G ∧ Balanced H ∧
        countEdges G univ univ - countEdges H univ univ ≤ e * (Y * (P.card : ℝ)^2) ∧
        F (j+1) H) :
    ∃ G : Edges α, G ≤ E ∧ Balanced G ∧ F n G ∧ ∃ R,
      State (1/Y) d b (n * e) (kernel Y P E) (kernel Y P G) R ∧
      d * mass (1/Y) R ≤ 8 * (n * e) ∧
      Design (1/Y) (kernel Y P G) (U \ R) (W \ R) (fun i => V i \ R)
        (t / 2) (d / 2) σ (β / 2) := by
  let L := fun j (T : α → α → ℝ) (_ : Finset α) =>
    ∃ G : Edges α, G ≤ E ∧ Balanced G ∧ F j G ∧ T = kernel Y P G
  have hL : L 0 (kernel Y P E) ∅ := ⟨E,le_rfl,hsym,h₀,rfl⟩
  have hY := hpos.ypos
  suffices ∃ T R, L n T R ∧ State (1/Y) d b (n * e) (kernel Y P E) T R ∧
      d * mass (1/Y) R ≤ 8 * (n * e) ∧ Design (1/Y) T (U \ R) (W \ R)
        (fun i => V i \ R) (t / 2) (d / 2) σ (β / 2) by
    obtain ⟨T,R,⟨G,hg,hgs,hfg,rfl⟩,st,hcost,hd⟩ := this
    exact ⟨G,hg,hgs,hfg,R,st,hcost,hd⟩
  apply h.iterate L hL n he hn
  intro j hj T R hT hd
  obtain ⟨G,hg,hgs,hfg,rfl⟩ := hT
  obtain ⟨H,hh,hhs,hl,hr⟩ := lift j hj G hg hgs hfg R hd
  have hHE := hh.trans hg
  refine ⟨kernel Y P H,(hpos.sub hHE).bounds hhs hP,kernel_mono hY.le hh P, ?_, ?_⟩
  · rw [kernel_edges hY, kernel_edges hY, ← sub_div, div_le_iff₀ (by positivity)]
    exact hl
  · intro S _
    refine ⟨induced H (univ \ S),(induced_le _ _).trans hHE,hhs.induced _,
      hsub hr (induced_le _ _),?_⟩
    rw [kernel_induced]
    rfl

end Chowla.Paths
end
end

-- Chowla.Paths.Spread
/-! # Propagating the strong and weak walks

The first weak step uses the comparison from the original graph. The next
five use only the degree conditions and the unit column sum bound.
-/

noncomputable section
noncomputable section
open Finset
namespace Chowla.Paths

variable {α : Type*} [Fintype α] [DecidableEq α] {w C ε t d σ β e : ℝ}
  {T Ts Tw : α → α → ℝ} {U W S : Finset α} {V : ℕ → Finset α}

theorem Design.side_le_one (h : Design w T U W V t d σ β) : t ≤ 1 := by
  have hp : 0 < mass w U := (h.dpos.trans_le h.small).trans_le h.left
  have hu : U.Nonempty := by
    by_contra! hh
    simp [hh,mass] at hp
  obtain ⟨x,hx⟩ := hu
  exact (h.toRight x hx).trans (h.bounds.deg_le _ _)

theorem missing_first (h : Design w T U W V t d σ β) (hc : Majorant w C ε T)
    (hm : mass w (univ : Finset α) ≤ 2) (hw : Bounds w Tw)
    (hle : ∀ x y, Tw x y ≤ T x y)
    (hloss : edges w T univ univ - edges w Tw univ univ ≤ e)
    (he : ε ≤ e) (hsig : C * σ ≤ t / 2) (hu : mass w (missing Ts Tw S 0 U) < σ) :
    e + mass w (missing Ts Tw S 1 W) ≤ 4 * e * (2 / t) := by
  let A := missing Ts Tw S 0 U
  let B := missing Ts Tw S 1 W
  have ht := h.dpos.trans_le h.small
  have ha : C * mass w A ≤ t / 2 :=
    (mul_le_mul_of_nonneg_left hu.le hc.nonneg).trans hsig
  have h₁ : t * mass w B ≤ e + edges w T B A :=
    missing_edges h.bounds hw hle hloss h.toLeft Ts S 0
  have h₂ := hc.rect h.bounds B A
  have h₃ : mass w B + mass w A ≤ 4 := by
    linarith [(mass_mono h.bounds.hw (subset_univ B)).trans hm,
      (mass_mono h.bounds.hw (subset_univ A)).trans hm]
  have h₄ := mul_le_mul_of_nonneg_right ha (mass_nonneg h.bounds.hw B)
  have h₅ := mul_le_mul_of_nonneg_left h₃ hc.eps
  have h₆ : t * mass w B ≤ 6 * e := by linarith
  rw [← mul_div_assoc, le_div_iff₀ ht]
  change (e + mass w B) * t ≤ _
  have he' := hc.eps.trans he
  linarith [mul_le_of_le_one_right he' h.side_le_one]

theorem missing_layers (h : Design w T U W V t d σ β)
    (hw : Bounds w Tw) (hle : ∀ x y, Tw x y ≤ T x y)
    (hloss : edges w T univ univ - edges w Tw univ univ ≤ e)
    (he : 0 ≤ e) (hW : e + mass w (missing Ts Tw S 1 W) ≤ 4 * e * (2 / t))
    (i : ℕ) (hi : i ≤ 4) :
    e + mass w (missing Ts Tw S (2+i) (V i)) ≤
      4 * e * (2 / t) ^ 2 * (2 / d) ^ i := by
  have ht := h.dpos.trans_le h.small
  induction i with
  | zero =>
    have h₀ : ∀ x ∈ V 0 \ W, t ≤ deg w T x W := by
      intro x hx
      rw [h.start] at hx
      obtain ⟨hmem,hn⟩ := mem_sdiff.mp hx
      exact h.toRight x ((mem_union.mp hmem).resolve_right hn)
    have h₁ := missing_step h.bounds hw hle hloss he ht h.side_le_one h₀ Ts S 1
    refine h₁.trans ?_
    rw [pow_zero,mul_one,sq,← mul_assoc]
    exact mul_le_mul_of_nonneg_right hW (by positivity)
  | succ i ih =>
    have h₁ := missing_step h.bounds hw hle hloss he h.dpos
      (h.small.trans h.side_le_one) (h.new i hi) Ts S (2+i)
    refine h₁.trans ?_
    rw [pow_succ (2/d), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (ih (Nat.le_of_succ_le hi))
      (div_nonneg (by norm_num) h.dpos.le)

/-- Quantitative exceptional mass with separate dependence on both the
bipartite degree threshold t and the new-layer threshold d. -/
theorem Design.spread_sharp (h : Design w T U W V t d σ β) (hc : Majorant w C ε T)
    (hm : mass w (univ : Finset α) ≤ 2) (hs : Bounds w Ts) (hw : Bounds w Tw)
    (h₁ : ∀ x y, Ts x y ≤ T x y) (h₂ : ∀ x y, Tw x y ≤ T x y)
    (hsLoss : edges w T univ univ - edges w Ts univ univ < β / 4)
    (hwLoss : edges w T univ univ - edges w Tw univ univ ≤ e)
    (he : ε ≤ e) (hsig : C * σ ≤ t / 2) (hS : S ⊆ U) (hSm : σ ≤ mass w S) :
    ∃ R ⊆ V 4, mass w R ≤ 4 * e * (2 / t) ^ 2 * (2 / d) ^ 4 ∧
      ∀ x ∈ V 4 \ R, ∃ y, Reaches Ts S 4 y ∧ Reaches Tw {y} 6 x := by
  have hu := missing_strong h.bounds hs h₁ h.paths hsLoss hS hSm Tw
  have hW := missing_first h hc hm hw h₂ hwLoss he hsig hu
  have he' := hc.eps.trans he
  have hL := missing_layers h hw h₂ hwLoss he' hW 4 le_rfl
  refine ⟨missing Ts Tw S 6 (V 4), missing_subset _ _ _ _ _,
    (le_add_of_nonneg_left he').trans hL, ?_⟩
  intro x hx
  obtain ⟨hx',hn⟩ := mem_sdiff.mp hx
  exact Classical.byContradiction fun hne => hn (mem_missing.mpr ⟨hx',hne⟩)

/-- Four strong steps and six weak steps suffice at every surviving layer. -/
theorem Design.spread (h : Design w T U W V t d σ β) (hc : Majorant w C ε T)
    (hm : mass w (univ : Finset α) ≤ 2) (hs : Bounds w Ts) (hw : Bounds w Tw)
    (h₁ : ∀ x y, Ts x y ≤ T x y) (h₂ : ∀ x y, Tw x y ≤ T x y)
    (hsLoss : edges w T univ univ - edges w Ts univ univ < β / 4)
    (hwLoss : edges w T univ univ - edges w Tw univ univ ≤ e)
    (he : ε ≤ e) (hsig : C * σ ≤ t / 2) (hS : S ⊆ U) (hSm : σ ≤ mass w S) :
    ∃ R ⊆ V 4, mass w R ≤ 10 * e * (2 / d) ^ 6 ∧
      ∀ x ∈ V 4 \ R, ∃ y, Reaches Ts S 4 y ∧ Reaches Tw {y} 6 x := by
  obtain ⟨R,hR,hmR,hr⟩ := h.spread_sharp hc hm hs hw h₁ h₂ hsLoss hwLoss he hsig hS hSm
  have he' := hc.eps.trans he
  have hd := h.dpos
  have ht := hd.trans_le h.small
  refine ⟨R,hR,hmR.trans ?_,hr⟩
  rw [show (6 : ℕ) = 2 + 4 from rfl, pow_add, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  exact mul_le_mul (by linarith)
    (pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_left (by norm_num) hd h.small) _)
    (sq_nonneg _) (by positivity)

end Chowla.Paths
end
end

-- Chowla.PrimeTwist.CentralDiff
/-!
# Recovering central coefficient errors from real comparisons

The physical comparison polynomial has degree bounded by the supplied
coordinate and right-factor degrees. Its coefficients follow from a
bound on the original short window.
-/

noncomputable section

open Complex MeasureTheory Filter Topology
open scoped ArithmeticFunction.vonMangoldt Classical

namespace Chowla.PrimeTwist.Spectrum
open Finset
open scoped ComplexConjugate

open Polynomial

variable {N : ℕ} {z w : ℕ → ℝ} {p q : ℕ} {D : ℕ → ℤ} {H c r Z : ℝ}

/-- Physical left side of the comparison after subtracting its right
polynomial in the original time variable. -/
def centralDiff (N : ℕ) (z w : ℕ → ℝ) (p q : ℕ) (D : ℕ → ℤ) : ℝ[X] :=
  ∑ i ∈ range (N+1), C ((q : ℝ)^i * z i - (p : ℝ)^i * w i - D i) * X ^ i

theorem centralDiff_degree (N : ℕ) (z w : ℕ → ℝ) (p q : ℕ) (D : ℕ → ℤ) :
    (centralDiff N z w p q D).natDegree ≤ N := by
  refine natDegree_sum_le_of_forall_le _ _ fun i hi => ?_
  refine (natDegree_C_mul_le _ _).trans ?_
  rw [natDegree_X_pow]
  exact Nat.le_of_lt_succ (mem_range.mp hi)

theorem centralDiff_eval (N : ℕ) (z w : ℕ → ℝ) (p q : ℕ) (D : ℕ → ℤ) (t : ℝ) :
    (centralDiff N z w p q D).eval t =
      coeffEval N z (q*t) - coeffEval N w (p*t) - rightEval N D t := by
  rw [centralDiff, eval_finsetSum, rightEval, coeffEval, coeffEval, coeffEval,
    ← sum_sub_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [eval_mul, eval_C, eval_pow, eval_X, mul_pow, mul_pow]
  ring

theorem centralDiff_bound (hh : 0 ≤ H) (hr : 1 ≤ r)
    (hv : ∀ t : ℝ, |t - c| ≤ r →
      |coeffEval N z (q*t) - coeffEval N w (p*t) - rightEval N D t| ≤ H)
    (hc : (N : ℝ) + |c| ≤ Z) (hZ : 1 ≤ Z) {i : ℕ} (hi : i ≤ N) :
    |(q : ℝ)^i * z i - (p : ℝ)^i * w i - D i| ≤ remoteCost N Z H := by
  have he := window_coeff (centralDiff_degree N z w p q D) hh hr
    (fun s hs => by rw [centralDiff_eval]; exact hv s hs) hc hZ hi
  simpa only [centralDiff, finsetSum_coeff, coeff_C_mul_X_pow,
    Finset.sum_ite_eq, mem_range, Nat.lt_succ_of_le hi, ite_true] using he

end Chowla.PrimeTwist.Spectrum
end

-- Chowla.PrimeTwist.PolynomialEdge
/-!
# Polynomial comparison edges

The left factors are degree-bounded but may vary with both labels.
Their bounds extend to the finite enlarged window by interpolation.
-/

noncomputable section

open Complex MeasureTheory Filter Topology
open scoped ArithmeticFunction.vonMangoldt Classical

namespace Chowla.PrimeTwist.Spectrum
open Finset
open scoped ComplexConjugate

open Chowla.Lift

variable {α : Type*} [Fintype α] {B : Bracket α} {N : ℕ}
  {vx vy : ℕ → α → ℝ} {zx zy : ℕ → ℝ} {p q : ℕ} {c : α → ℤ} {D : ℕ → ℤ}
  {K b r t Z : ℝ}

/-- Polynomial left factor and the exact group identity. The bound on
the left factor is imposed only on the original comparison window. -/
structure PolynomialEdge (B : Bracket α) (N : ℕ)
    (vx vy : ℕ → α → ℝ) (zx zy : ℕ → ℝ) (p q : ℕ)
    (c : α → ℤ) (D : ℕ → ℤ) (K b r : ℝ) where
  e : α → Polynomial ℝ
  g : Polynomial ℝ
  edeg : ∀ i, (e i).natDegree ≤ N
  gdeg : g.natDegree ≤ N
  esmall : ∀ t : ℝ, |t - b| ≤ r → ∀ i, |(e i).eval t| ≤ K
  gsmall : ∀ t : ℝ, |t - b| ≤ r → |g.eval t| ≤ K
  horizontal : ∀ t : ℝ, vectorEval N vx (q * t) =
    (fun i => (e i).eval t) + vectorEval N vy (p * t) + fun i => (c i : ℝ)
  central : ∀ t : ℝ,
    coeffEval N zx (q * t) - coeffEval N zy (p * t) = rightEval N D t + g.eval t +
      B.apply (fun i => (e i).eval t) (vectorEval N vy (p * t)) +
      B.apply ((fun i => (e i).eval t) + vectorEval N vy (p * t)) (fun i => c i)

theorem PolynomialEdge.comparison
    (e : PolynomialEdge B N vx vy zx zy p q c D K b r) (ht : |t - b| ≤ r) :
    CentralComparison B N vx vy zx zy p q (fun i => c i) (rightEval N D t) K t :=
  ⟨_, _, e.esmall t ht, e.gsmall t ht, e.horizontal t, e.central t⟩

theorem PolynomialEdge.enlarge
    (e : PolynomialEdge B N vx vy zx zy p q c D K b r) (hK : 0 ≤ K) (hr : 0 < r)
    (ht : |t - b| ≤ Z * r) (hZ : 1 ≤ Z)
    {K' : ℝ} (hm : windowCost N * K * (((N : ℝ) + 1) * Z) ^ N ≤ K') :
    CentralComparison B N vx vy zx zy p q (fun i => c i) (rightEval N D t) K' t :=
  ⟨fun i => (e.e i).eval t, e.g.eval t,
    fun i => (window_extension (e.edeg i) hK hr (fun s hs => e.esmall s hs i) ht hZ).trans hm,
    (window_extension e.gdeg hK hr e.gsmall ht hZ).trans hm, e.horizontal t, e.central t⟩

end Chowla.PrimeTwist.Spectrum
end

-- Chowla.PrimeTwist.RawGraph
/-!
# Raw comparison graph at the terminal level

Central divisibility, polynomial comparisons and a horizontal chart
bound imply the hypotheses needed for rational clearance.
-/

noncomputable section

open Complex MeasureTheory Filter Topology
open scoped ArithmeticFunction.vonMangoldt Classical

namespace Chowla.PrimeTwist.Spectrum
open Finset
open scoped ComplexConjugate

open Chowla.Lift

variable {α ι : Type*} [Fintype α] {N M A : ℕ} {B : Bracket α} {W : α → ℝ}
  {V : Finset ι} {E : Edges ι} {X : ι → ℝ} {v : ι → ℕ → α → ℝ} {z : ι → ℕ → ℝ}
  {τ : ι → ℕ → ℤ} {D K h Y Q : ℝ}

def HorizontalControl (W : α → ℝ) (N A : ℕ) (K h Y x : ℝ) (v : ℕ → α → ℝ) : Prop :=
  ∀ u : ℝ, |u| ≤ ((A+3 : ℕ) : ℝ) →
    ∀ r, |chartResidual W u (vectorEval N v (chartPoint h x Y u)) r| ≤ K

/-- Every prescribed comparison, before rational clearance. The same
coefficient adjustment works on all of them. -/
structure RawGraph (B : Bracket α) (W : α → ℝ) (N A M : ℕ) (K h Y Q : ℝ)
    (X : ι → ℝ) (v : ι → ℕ → α → ℝ) (z : ι → ℕ → ℝ) (τ : ι → ℕ → ℤ)
    (E : Edges ι) (V : Finset ι) : Prop where
  support : ∀ ⦃i j p q⦄, (p,q) ∈ E i j → i ∈ V ∧ j ∈ V
  horizontal : ∀ i ∈ V, HorizontalControl W N A K h Y (X i) (v i)
  edge : ∀ ⦃i j p q⦄, (p,q) ∈ E i j →
    ∃ (c : α → ℤ) (D : ℕ → ℤ),
      Nonempty (PolynomialEdge B N (v i) (v j) (z i) (z j) p q c D K (h * X i / q) (h/Q)) ∧
      ∀ s, 0 < s → s ≤ N →
        (M : ℤ)^s ∣ D s + (q : ℤ)^s * τ i s - (p : ℤ)^s * τ j s

omit [Fintype α] in
/-- Capping the horizontal coordinate anywhere on the comparison window. -/
theorem HorizontalControl.opposite {x t R : ℝ} {w : ℕ → α → ℝ}
    (hv : HorizontalControl W N A K h Y x w)
    (hA : 1 ≤ A) (hY : 12 ≤ Y) (hx : Y ≤ x) (hh : 0 < h)
    (hW : ∀ i, |W i| ≤ R) (ht : |t - h * x| ≤ 3 * h) :
    ∀ i, |vectorEval N w t i| ≤ K + 4 * R := by
  obtain ⟨hu, hpt⟩ := localTime_extended hY hx hh ht
  have hc : (4 : ℝ) ≤ ((A+3 : ℕ) : ℝ) := by exact_mod_cast (show 4 ≤ A+3 by omega)
  have hb := hv _ (hu.trans hc)
  rw [hpt] at hb
  intro i
  let u := localTime h x Y t
  have hid : vectorEval N w t i =
      chartResidual W u (vectorEval N w t) i + u * W i :=
    (sub_add_cancel _ _).symm
  rw [hid]
  refine (abs_add_le _ _).trans (add_le_add (hb i) ?_)
  rw [abs_mul]
  exact mul_le_mul hu (hW i) (abs_nonneg _) (by norm_num)

variable {i j : ι} {p q : ℕ} {c : α → ℤ} {P : ℕ → ℤ}

/-- The edge horizontal constant tracks the exact logarithmic displacement. -/
theorem horizontal_edge (hp : Positions E X (dyadicPrimes Q) Y Q) (hh : 0 < h)
    (he : (p,q) ∈ E i j)
    (hc : PolynomialEdge B N (v i) (v j) (z i) (z j) p q c P K (h * X i / q) (h/Q))
    (hi : HorizontalControl W N A K h Y (X i) (v i))
    (hj : HorizontalControl W N A K h Y (X j) (v j)) :
    ∀ r, |(c r : ℝ) - delta Y X i j p q * W r| ≤ 3 * K := by
  have hQ := hp.qpos
  obtain ⟨hp', hq'⟩ := hp.labels he
  have hp₀ := (hp.primes p hp').pos
  have hq₀ := (hp.primes q hq').pos
  let Δ := delta Y X i j p q
  have hd := delta_small hp he
  have ht : |0 - Δ| ≤ ((A+3 : ℕ) : ℝ) := by
    rw [zero_sub, abs_neg]
    exact hd.trans (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) A])
  have hs : chartPoint h (X j) Y (0 - Δ) =
      p * (chartPoint h (X i) Y 0 / q) :=
    chartPoint_shift h hp.ypos hp₀ hq₀ (hp.xpos i) (hp.xpos j)
  have hu : chartPoint h (X i) Y 0 = h * X i := by simp [chartPoint]
  have hw : |chartPoint h (X i) Y 0 / q - h * X i / q| ≤ h/Q := by
    rw [hu, sub_self, abs_zero]
    positivity
  have hrel := hc.horizontal (chartPoint h (X i) Y 0 / q)
  rw [chartPoint_right _ _ _ _ hq₀, ← hs] at hrel
  intro r
  have ha := hi 0 (by rw [abs_zero]; positivity) r
  have hb := hj _ ht r
  have hg := hc.esmall _ hw r
  have hr := congrFun hrel r
  simp only [chartResidual, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.add_apply,
    zero_mul, zero_sub, sub_zero] at ha hb hr
  rw [abs_le] at ha hb hg ⊢
  change -(3 * K) ≤ (c r : ℝ) - Δ * W r ∧ (c r : ℝ) - Δ * W r ≤ 3*K
  constructor <;> linarith

def windowError (r : ℕ) (D K R : ℝ) :=
  K + 2 * (r : ℝ)^2 * D * (4*K + 4*R)^2

theorem central_window {R : ℝ} (hp : Positions E X (dyadicPrimes Q) Y Q)
    (hh : 0 < h) (hY : 12 ≤ Y) (hK : 0 ≤ K) (hR : 0 ≤ R) (hA : 1 ≤ A)
    (hB : B.Bounded D) (hW : ∀ t, |W t| ≤ R)
    (he : (p,q) ∈ E i j)
    (hc : PolynomialEdge B N (v i) (v j) (z i) (z j) p q c P K (h * X i / q) (h/Q))
    (hj : HorizontalControl W N A K h Y (X j) (v j))
    (hcv : ∀ t, |(c t : ℝ) - delta Y X i j p q * W t| ≤ 3 * K)
    {s : ℝ} (hs : |s - h * X i / q| ≤ h/Q) :
    |coeffEval N (z i) (q*s) - coeffEval N (z j) (p*s) - rightEval N P s| ≤
      windowError (Fintype.card α) D K R := by
  obtain ⟨e, g, he', hg, _, hz⟩ := hc.comparison hs
  let y := vectorEval N (v j) (p*s)
  have hy : ∀ t, |y t| ≤ K + 4 * R :=
    hj.opposite hA hY (hp.scale j).1 hh hW (opposite_window hp hh he hs)
  have hv : ∀ t, |(c t : ℝ)| ≤ 4*K + 4*R := by
    intro t
    have hm : |delta Y X i j p q * W t| ≤ R := by
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) ((delta_small hp he).trans (by norm_num))).trans
        (hW t)
    have ht := hcv t
    rw [abs_le] at hm ht ⊢
    constructor <;> linarith
  have h₁ := hB.eval (show 0 ≤ 4*K + 4*R by positivity) (x := e) (y := y)
    (fun t => (he' t).trans (by linarith)) (fun t => (hy t).trans (by linarith))
  have h₂ := hB.eval (show 0 ≤ 4*K + 4*R by positivity)
    (x := e+y) (y := fun r => (c r : ℝ))
    (fun t => (abs_add_le (e t) (y t)).trans (by linarith only [he' t, hy t, hK])) hv
  rw [hz, windowError, abs_le]
  rw [abs_le] at hg h₁ h₂
  unfold y at h₁ h₂
  constructor <;> linarith

end Chowla.PrimeTwist.Spectrum
end

-- Chowla.Lift.Raw
/-! # Rational edge comparisons before horizontal normalization -/

noncomputable section

namespace Chowla.Lift

open Polynomial Finset
noncomputable section
namespace Poly

open Chowla.PrimeTwist.Spectrum

variable {α ι : Type*} [Fintype ι]

/-- Rational horizontal coordinate with a prescribed common denominator. -/
def rightVector (d b : ℕ) (c : ℕ → ι → ℤ) (t : ℝ) : ι → ℝ :=
  fun i => rightEval d (fun j => c j i) t / b

/-- Polynomial edge data before removal of the rational horizontal part.
The right factor may vary from edge to edge, but b is common. -/
structure RawEdge (B : Bracket ι) (d b : ℕ) (vx vy : ℕ → ι → ℝ)
    (zx zy : ℕ → ℝ) (p q : ℕ) (c : ℕ → ι → ℤ) (D : ℕ → ℤ) (K m r : ℝ) where
  e : ι → Polynomial ℝ
  g : Polynomial ℝ
  edeg : ∀ i, (e i).natDegree ≤ d
  gdeg : g.natDegree ≤ d
  esmall : ∀ t : ℝ, |t - m| ≤ r → ∀ i, |(e i).eval t| ≤ K
  gsmall : ∀ t : ℝ, |t - m| ≤ r → |g.eval t| ≤ K
  horizontal : ∀ t : ℝ, vectorEval d vx (q * t) =
    (fun i => (e i).eval t) + vectorEval d vy (p * t) + rightVector d b c t
  central : ∀ t : ℝ,
    coeffEval d zx (q * t) - coeffEval d zy (p * t) = rightEval d D t / b + g.eval t +
      B.apply (fun i => (e i).eval t) (vectorEval d vy (p * t)) +
      B.apply ((fun i => (e i).eval t) + vectorEval d vy (p * t)) (rightVector d b c t)

/-- All prescribed edges have rational polynomial comparisons. -/
def Raw (B : Bracket ι) (d b : ℕ) (E : α → α → Finset (ℕ × ℕ))
    (x : α → ℝ) (v : α → ℕ → ι → ℝ) (z : α → ℕ → ℝ) (Q h K : ℝ) : Prop :=
  ∀ ⦃a l p q⦄, (p,q) ∈ E a l → ∃ c D,
    Nonempty (RawEdge B d b (v a) (v l) (z a) (z l) p q c D K (h*x a/q) (h/Q))

end Poly
end
end Chowla.Lift
end

-- Chowla.PrimeTwist.FrequentStatement
/-! # A common horizontal obstruction on a positive proportion of vertices -/

noncomputable section
open Filter Finset Chowla.Lift Chowla.Lift.Poly
namespace Chowla.PrimeTwist.Spectrum

/-- The same multiplier and the same nonzero integral horizontal form work
at every selected vertex. The approximating integral polynomial may depend
on the vertex. Both the height and the reciprocal proportion have polynomial
bounds in the original parameter. -/
def Frequent.{u,v} (r d : ℕ) : Prop :=
  ∃ (C : ℕ) (c : ℝ), 0 < C ∧ 0 < c ∧
    ∀ᶠ Y : ℝ in atTop, ∀ Q : ℝ, Real.log Y ^ 1000000 ≤ Q → Q^3 ≤ Y →
      ∀ {α : Type u} {ι : Type v} [Fintype ι] [Fintype α] [DecidableEq α] [Nonempty α]
        {B : Bracket ι} {b₀ : ℕ} {E : Edges α} {x : α → ℝ}
        {v : α → ℕ → ι → ℝ} {z : α → ℕ → ℝ} {h T : ℝ},
        Fintype.card ι = r → Positions E x (dyadicPrimes Q) Y Q → Balanced E →
        2 ≤ T → T ≤ ((dyadicPrimes Q).card:ℝ)^c → Q^20 ≤ h → h ≤ Y →
        Y * ((dyadicPrimes Q).card:ℝ)^2 ≤ T * countEdges E univ univ →
        0 < b₀ → (b₀:ℝ) ≤ T → B.Bounded T → Raw B d b₀ E x v z Q h T →
        ∃ (S : Finset α) (a : ℕ) (m : ι → ℤ), Y ≤ T^C * S.card ∧
          0 < a ∧ (a:ℝ) ≤ T^C ∧ b₀ ∣ a ∧ m ≠ 0 ∧ (∀ t, |(m t : ℝ)| ≤ T^C) ∧
          ∀ i ∈ S, ∃ D : ℕ → ℤ, ∀ s : ℝ, |s - h * x i| ≤ h →
            |(a:ℝ) * (∑ t, (m t : ℝ) * vectorEval d (v i) s t) - rightEval d D s| ≤ T^C

end Chowla.PrimeTwist.Spectrum
end

-- Chowla.PrimeTwist.GeometryHeight
/-!
# Choosing one height exponent for real coordinates

A single exponent controls every positive coefficient after clearance.
The exponent depends on the degree and the input polynomial growth,
independently of the lift level and the vertex constants.
-/

noncomputable section

open Complex MeasureTheory Filter Topology
open scoped ArithmeticFunction.vonMangoldt Classical

namespace Chowla.PrimeTwist.Spectrum
open Finset
open scoped ComplexConjugate

open Chowla.Lift

variable {α ι : Type*} [Fintype α] [DecidableEq ι]
  {N a M l : ℕ} {B : Bracket α} {W : α → ℝ}
  {V : Finset ι} {E : Edges ι} {X : ι → ℝ} {v : ι → ℕ → α → ℝ}
  {D h U H Y Q : ℝ}

/-- A common polynomial exponent for the real chart correction. -/
def geometryHeight (N a : ℕ) := 3 * a + 2 + 3 * N

theorem loop_residue_height (hY : 2 ≤ Y) (hH : 0 ≤ H)
    (hl : (l : ℝ) ≤ Y ^ a) (hu : loopBound l U ≤ Y ^ a) (hh : H ≤ Y ^ a) :
    residueBound l U H ≤ Y ^ (3 * a + 2) := by
  have hY₀ : 1 ≤ Y := by linarith
  have hp : 0 ≤ loopBound l U := by unfold loopBound; positivity
  have h₂ : 2 ≤ Y ^ 2 := by nlinarith
  calc
    _ ≤ (Y ^ 2 * Y ^ a * Y ^ a) * Y ^ a := by
      unfold residueBound
      gcongr
    _ = _ := by
      rw [← pow_add, ← pow_add, ← pow_add]
      congr 1
      omega

theorem point_height (hY : 2 ≤ Y) (hh₁ : 0 ≤ h) (hh₂ : h ≤ Y)
    {x : ℝ} (hx₁ : 0 ≤ x) (hx₂ : x ≤ 2 * Y) {j : ℕ} (hj : j ≤ N) :
    |(h*x)^j| ≤ Y ^ (3 * N) := by
  have hY₁ : 1 ≤ Y := by linarith
  have hY₀ : 0 ≤ Y := by linarith
  have h₁ : h*x ≤ Y^3 := by
    exact (mul_le_mul hh₂ hx₂ hx₁ hY₀).trans
      (by nlinarith [mul_le_mul_of_nonneg_left hY (sq_nonneg Y)])
  rw [abs_of_nonneg (by positivity : 0 ≤ (h*x)^j), pow_mul]
  exact (pow_le_pow_left₀ (by positivity) h₁ j).trans
    (pow_le_pow_right₀ (one_le_pow₀ hY₁) hj)

theorem bracket_height (hY : 2 ≤ Y) (hr : (Fintype.card α : ℝ) ≤ Y)
    (hB : B.Bounded D) (hD : D ≤ Y ^ a)
    (hW : ∀ t, |W t| ≤ Y ^ a) {v : α → ℝ} (hv : ∀ t, |v t| ≤ Y ^ a) :
    |B.apply W v| ≤ Y ^ (3 * a + 2) := by
  have hY₀ : 0 < Y := by linarith
  have hD₀ := hB.nonneg
  refine (hB.eval (by positivity) hW hv).trans ?_
  calc
    _ ≤ Y ^ 2 * Y ^ a * (Y ^ a) ^ 2 := by gcongr
    _ = _ := by
      rw [← pow_mul, ← pow_add, ← pow_add]
      congr 1
      omega

theorem LoopBudget.height (hb : LoopBudget E (dyadicPrimes Q) V N M l U H)
    (hp : Positions E X (dyadicPrimes Q) Y Q)
    (hY : 2 ≤ Y) (hr : (Fintype.card α : ℝ) ≤ Y)
    (hh₁ : 0 ≤ h) (hh₂ : h ≤ Y)
    (hl : (l : ℝ) ≤ Y ^ a) (hu : loopBound l U ≤ Y ^ a) (hH : H ≤ Y ^ a)
    (hB : B.Bounded D) (hD : D ≤ Y ^ a) (hW : ∀ t, |W t| ≤ Y ^ a)
    (hv : ∀ i ∈ V, ∀ j ∈ range (N+1), j ≠ 0 → ∀ t, |v i j t| ≤ Y ^ a) :
    ClearanceHeight B W N (geometryHeight N a) l h Y U H X v V := by
  intro i hi j hj hj₀
  have hY₀ := hp.ypos
  have hx := point_height hY hh₁ hh₂ (hp.xpos i).le (hp.scale i).2
    (Nat.le_of_lt_succ (mem_range.mp hj))
  have hz := loop_residue_height hY hb.scale hl hu hH
  have hv' := bracket_height hY hr hB hD hW (hv i hi j hj hj₀)
  rw [geometryHeight, pow_add, abs_mul]
  exact ⟨mul_le_mul hz hx (abs_nonneg _) (by positivity),
    mul_le_mul hv' hx (abs_nonneg _) (by positivity)⟩

end Chowla.PrimeTwist.Spectrum
end

-- Chowla.PrimeTwist.Delete
/-!
# Deleting all vertices with a local witness

An ordered pair of prime labels determines at most one neighbor of a given
vertex. On a balanced graph, deleting a vertex therefore costs at most twice
the number of ordered pairs of labels. If every sufficiently large induced
graph contains a witness, the full graph has many witnesses.
-/

noncomputable section
open Finset Chowla.Lift
namespace Chowla.PrimeTwist.Spectrum

variable {ι : Type*} {E : Edges ι} {P : Finset ℕ} {S : Finset ι}
  {Y T : ℝ}

private theorem mass_rows_le (h : Labelling E P) (U V : Finset ι) :
    countEdges E U V ≤ U.card * (P.card:ℝ)^2 := by
  classical
  rw [count_rows]
  calc
    _ ≤ ∑ _i ∈ U, (P.card:ℝ)^2 := sum_le_sum fun i _ => by exact_mod_cast h.row_le V i
    _ = _ := by rw [sum_const,nsmul_eq_mul]

private theorem mass_symm (h : Balanced E) (U V : Finset ι) :
    countEdges E U V = countEdges E V U := by
  unfold countEdges
  rw [sum_comm]
  exact congrArg Nat.cast (sum_congr rfl fun j _ => sum_congr rfl fun i _ => h.card i j)

private theorem mass_partition (E : Edges ι) (U V : Finset ι)
    (f : ι → Prop) [DecidablePred f] :
    countEdges E U V =
      countEdges E (U.filter f) V + countEdges E (U.filter fun i => ¬ f i) V := by
  unfold countEdges
  rw [← Nat.cast_add, sum_filter_add_sum_filter_not]

theorem delete_bound (hl : Labelling E P) (hb : Balanced E) (S : Finset ι)
    (f : ι → Prop) [DecidablePred f] :
    countEdges E S S ≤ 2 * (S.filter f).card * (P.card:ℝ)^2 +
      countEdges E (S.filter fun i => ¬ f i) (S.filter fun i => ¬ f i) := by
  let U := S.filter f
  let V := S.filter fun i => ¬ f i
  have h₁ : countEdges E S S = countEdges E U S + countEdges E V S :=
    mass_partition E S S f
  have h₂ : countEdges E V S = countEdges E U V + countEdges E V V :=
    (mass_symm hb V S).trans (mass_partition E S V f)
  change countEdges E S S ≤ 2 * U.card * (P.card:ℝ)^2 + countEdges E V V
  rw [h₁,h₂]
  linarith only [mass_rows_le hl U S,mass_rows_le hl U V]

/-- If every subset retaining at least a fraction `T⁻²` of the reference mass
contains a witness, there are at least `Y / T³` vertices with witnesses. -/
theorem many_of_supported (hl : Labelling E P) (hb : Balanced E)
    (ht : 2 ≤ T) (hm : Y * (P.card:ℝ)^2 ≤ T * countEdges E S S)
    (f : ι → Prop)
    (hs : ∀ U ⊆ S, Y * (P.card:ℝ)^2 ≤ T^2 * countEdges E U U → ∃ i ∈ U, f i) :
    ∃ V ⊆ S, Y ≤ T^3 * V.card ∧ ∀ i ∈ V, f i := by
  classical
  let U := S.filter fun i => ¬ f i
  let V := S.filter f
  have ht₀ : 0 ≤ T := by linarith
  have hu : T^2 * countEdges E U U < Y * (P.card:ℝ)^2 := by
    apply lt_of_not_ge
    intro h
    obtain ⟨i,hi,hf⟩ := hs U (filter_subset _ _) h
    exact (mem_filter.mp hi).2 hf
  have hu' : 2*T * countEdges E U U < Y * (P.card:ℝ)^2 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      (show 2*T ≤ T^2 by nlinarith) (by unfold countEdges; positivity)) hu
  have hd : countEdges E S S ≤ 2 * V.card * (P.card:ℝ)^2 + countEdges E U U :=
    delete_bound hl hb S f
  have hy : Y ≤ 4*T * V.card := by
    by_contra! hn
    linarith only [hm,hu',mul_le_mul_of_nonneg_left hd ht₀,
      mul_le_mul_of_nonneg_right hn.le (sq_nonneg (P.card:ℝ))]
  refine ⟨V, filter_subset _ _, hy.trans ?_, fun i hi => (mem_filter.mp hi).2⟩
  refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
  rw [pow_succ]
  exact mul_le_mul_of_nonneg_right (by nlinarith) ht₀

end Chowla.PrimeTwist.Spectrum
end

-- Chowla.Bipartition.Inverse
/-! # Reversing comparisons in the two-step quotient -/

noncomputable section
noncomputable section
open Finset Polynomial

namespace Chowla.Lift.Poly
open PrimeTwist.Spectrum

variable {ι : Type*}

theorem eval_neg_integer (d : ℕ) (D : ℕ → ℤ) (t : ℝ) :
    rightEval d (-D) t = -rightEval d D t := by
  simp only [rightEval,coeffEval,Pi.neg_apply,Int.cast_neg,neg_mul,sum_neg_distrib]

theorem eval_neg_vector (d b : ℕ) (c : ℕ → ι → ℤ) (t : ℝ) :
    rightVector d b (-c) t = -rightVector d b c t := by
  funext i
  exact (congrArg (· / (b:ℝ)) (eval_neg_integer d (fun j => c j i) t)).trans
    (neg_div ..)

variable [Fintype ι]

theorem reverse_central (B : Bracket ι)
    {x y u c : ι → ℝ} {z w D g : ℝ} (h : x = u+y+c)
    (hz : z-w = D + g + B.apply u y + B.apply (u+y) c) :
    w-z = -D + -g + B.apply (-u) x + B.apply (-u+x) (-c) := by
  have hn (a b : ι → ℝ) : B.apply (-a) b = -B.apply a b := by
    simp only [Bracket.apply,Pi.neg_apply,mul_neg,neg_mul,sum_neg_distrib]
  have hn' (a b : ι → ℝ) : B.apply a (-b) = -B.apply a b := by
    simp only [Bracket.apply,Pi.neg_apply,mul_neg,sum_neg_distrib]
  rw [h]
  simp only [Bracket.add_right,Bracket.add_left,hn,hn',Bracket.self] at hz ⊢
  linarith

variable {B : Bracket ι} {d b p q : ℕ} {vx vy : ℕ → ι → ℝ} {zx zy : ℕ → ℝ}
    {c : ℕ → ι → ℤ} {D : ℕ → ℤ} {K K' m m' r : ℝ}

def reverseCost (d : ℕ) (K : ℝ) := windowCost d * K * (((d : ℝ) + 1) * 2) ^ d

def RawEdge.weaken (e : RawEdge B d b vx vy zx zy p q c D K m r) (hu : K ≤ K') :
    RawEdge B d b vx vy zx zy p q c D K' m r :=
  ⟨e.e,e.g,e.edeg,e.gdeg,fun t ht i => (e.esmall t ht i).trans hu,
    fun t ht => (e.gsmall t ht).trans hu,e.horizontal,e.central⟩

def RawEdge.inverse (e : RawEdge B d b vx vy zx zy p q c D K m r)
    (hK : 0 ≤ K) (hr : 0 < r) (hmm : |m'-m| ≤ r) (hu : reverseCost d K ≤ K') :
    RawEdge B d b vy vx zy zx q p (-c) (-D) K' m' r := by
  have hs (t : ℝ) (ht : |t-m'| ≤ r) : |t-m| ≤ 2*r :=
    (abs_sub_le t m' m).trans (by linarith)
  refine ⟨fun i => -e.e i,-e.g,fun i => ?_,?_,?_,?_,?_,?_⟩
  · simpa using e.edeg i
  · simpa using e.gdeg
  · intro t ht i
    rw [eval_neg,abs_neg]
    exact (window_extension (e.edeg i) hK hr (fun s hh => e.esmall s hh i)
      (hs t ht) (by norm_num)).trans hu
  · intro t ht
    rw [eval_neg,abs_neg]
    exact (window_extension e.gdeg hK hr e.gsmall (hs t ht) (by norm_num)).trans hu
  · intro t
    have he : (fun i => (-e.e i).eval t) = -(fun i => (e.e i).eval t) := by
      funext i
      simp only [eval_neg,Pi.neg_apply]
    rw [eval_neg_vector,he,e.horizontal]
    abel
  · intro t
    have he : (fun i => (-e.e i).eval t) = -(fun i => (e.e i).eval t) := by
      funext i
      simp only [eval_neg,Pi.neg_apply]
    rw [eval_neg_integer,neg_div,eval_neg,eval_neg_vector,he]
    exact reverse_central B (e.horizontal t) (e.central t)

end Chowla.Lift.Poly
end
end

-- Chowla.Bipartition.Cut
/-! # A bipartition keeping directed comparisons -/

noncomputable section
noncomputable section
open Finset
open scoped Classical

namespace Chowla.Bipartition
open Lift

variable {α : Type*} {E : Edges α} {x y : α} {p q : ℕ}

def forward (σ : α → Bool) (E : Edges α) : Edges α :=
  fun x y => if σ x = false ∧ σ y = true then E x y else ∅

theorem mem_forward {σ : α → Bool} :
    (p,q) ∈ forward σ E x y ↔ σ x = false ∧ σ y = true ∧ (p,q) ∈ E x y := by
  unfold forward
  split <;> simp_all

private def toggle (x : α) : Equiv.Perm (α → Bool) where
  toFun f i := if i = x then !(f i) else f i
  invFun f i := if i = x then !(f i) else f i
  left_inv f := by funext i; by_cases h : i=x <;> simp [h]
  right_inv f := by funext i; by_cases h : i=x <;> simp [h]

private theorem toggle_eval (x i : α) (f : α → Bool) :
    toggle x f i = if i = x then !(f i) else f i := rfl

variable [Fintype α]

private theorem average_pair (E : Edges α) (x y : α)
    (hoff : ∀ ⦃x y p q⦄, (p,q) ∈ E x y → x ≠ y) :
    (∑ _σ : α → Bool, ((E x y).card : ℝ)) =
      4 * ∑ σ : α → Bool, ((forward σ E x y).card : ℝ) := by
  by_cases he : x=y
  · have h₀ : E x y = ∅ := eq_empty_iff_forall_notMem.mpr fun ⟨p,q⟩ hp => hoff hp he
    simp [forward,h₀]
  let f (σ : α → Bool) : ℝ := (forward σ E x y).card
  have ht (σ : α → Bool) :
      ((E x y).card:ℝ) =
        f σ + f (toggle x σ) + f (toggle y σ) + f (toggle x (toggle y σ)) := by
    cases hx : σ x <;> cases hy : σ y <;>
      simp [f,forward,toggle_eval,hx,hy,he,Ne.symm he]
  have h₁ := Equiv.sum_comp (toggle x) f
  have h₂ := Equiv.sum_comp (toggle y) f
  have h₃ := Equiv.sum_comp (toggle y) (fun σ => f (toggle x σ))
  change (∑ σ, f (toggle x (toggle y σ))) = ∑ σ, f (toggle x σ) at h₃
  rw [sum_congr rfl (fun σ _ => ht σ),sum_add_distrib,sum_add_distrib,sum_add_distrib]
  change (∑ σ, f σ) + _ + _ + _ = 4 * ∑ σ, f σ
  linarith

theorem exists_forward (E : Edges α) (hoff : ∀ ⦃x y p q⦄, (p,q) ∈ E x y → x ≠ y) :
    ∃ σ : α → Bool, countEdges E univ univ ≤ 4 * countEdges (forward σ E) univ univ := by
  have havg : (∑ _σ : α → Bool, countEdges E univ univ) =
      ∑ σ : α → Bool, 4 * countEdges (forward σ E) univ univ := by
    simp only [countEdges,Nat.cast_sum,mul_sum]
    conv_lhs => rw [sum_comm]
    conv_rhs => rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    conv_lhs => rw [sum_comm]
    conv_rhs => rw [sum_comm]
    refine sum_congr rfl fun y _ => ?_
    rw [← mul_sum]
    exact average_pair E x y hoff
  obtain ⟨σ,_,hσ⟩ := exists_le_of_sum_le univ_nonempty havg.le
  exact ⟨σ,hσ⟩

/-- Reverse the comparison and swap the labels on the return edge. -/
def mirror (D : Edges α) : Edges α :=
  fun x y => D x y ∪ (D y x).image Prod.swap

omit [Fintype α] in
theorem mem_mirror : (p,q) ∈ mirror E x y ↔ (p,q) ∈ E x y ∨ (q,p) ∈ E y x := by
  rw [mirror,mem_union]
  constructor
  · rintro (h|h)
    · exact Or.inl h
    obtain ⟨⟨u,v⟩,hu,e⟩ := mem_image.mp h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (show (v,u) = (p,q) from e)
    exact Or.inr hu
  rintro (h|h)
  · exact Or.inl h
  exact Or.inr (mem_image_of_mem Prod.swap h)

omit [Fintype α] in
theorem mirror_balanced (E : Edges α) : Balanced (mirror E) := by
  intro i j a b h
  exact mem_mirror.mpr (mem_mirror.mp h).symm

omit [Fintype α] in
theorem mirror_le {D : Edges α} (h : D ≤ E) (hb : Balanced E) : mirror D ≤ E := by
  rintro i j ⟨p,q⟩ h'
  rcases mem_mirror.mp h' with he|he
  · exact h _ _ he
  · exact hb (h _ _ he)

theorem doubled (E : Edges α) (σ : α → Bool) :
    countEdges (mirror (forward σ E)) univ univ = 2 * countEdges (forward σ E) univ univ := by
  have h (x y : α) : (mirror (forward σ E) x y).card =
      (forward σ E x y).card + (forward σ E y x).card := by
    have hd : Disjoint (forward σ E x y) ((forward σ E y x).image Prod.swap) := by
      refine disjoint_left.mpr ?_
      rintro ⟨p,q⟩ hf hb
      obtain ⟨⟨u,v⟩,hg,_⟩ := mem_image.mp hb
      have ht := mem_forward.mp hf
      have ht' := mem_forward.mp hg
      simp [ht.1] at ht'
    rw [mirror,card_union_of_disjoint hd,card_image_of_injective _ Prod.swap_injective]
  simp only [countEdges,h,sum_add_distrib,Nat.cast_add,two_mul]
  rw [sum_comm (f := fun x y => (forward σ E y x).card)]

/-- There is a balanced subgraph made entirely of the retained directed
edges and their inverses. Its total count is at least half the directed
count before cutting. -/
theorem symmetrize {D : Edges α} (hb : Balanced E) (hs : D ≤ E)
    (hoff : ∀ ⦃x y p q⦄, (p,q) ∈ D x y → x ≠ y) :
    ∃ σ : α → Bool, ∃ E' : Edges α, E' ≤ E ∧ Balanced E' ∧
      countEdges D univ univ ≤ 2 * countEdges E' univ univ ∧
      ∀ ⦃x y p q⦄, (p,q) ∈ E' x y →
        (σ x = false ∧ σ y = true ∧ (p,q) ∈ D x y) ∨
        (σ y = false ∧ σ x = true ∧ (q,p) ∈ D y x) := by
  obtain ⟨σ,hσ⟩ := exists_forward D hoff
  have hf : forward σ D ≤ D := by
    rintro x y ⟨p,q⟩ hxy
    exact (mem_forward.mp hxy).2.2
  refine ⟨σ,_,mirror_le (hf.trans hs) hb,mirror_balanced _,?_,?_⟩
  · rw [doubled]
    linarith
  · intro x y p q h
    exact (mem_mirror.mp h).imp mem_forward.mp mem_forward.mp

end Chowla.Bipartition
end
end

-- Chowla.Bipartition.Selection
/-! # Selecting a common rational comparison -/

noncomputable section
noncomputable section
open Finset
open scoped Classical

namespace Chowla.Bipartition
open Lift

variable {α γ : Type*} [Fintype α] {E : Edges α} {C : Finset γ}

/-- An edge can have more than one admissible label. Overlap only
improves the sum of the counts. -/
theorem pigeonhole (E : Edges α) (h : 0 < countEdges E univ univ)
    (R : γ → α → α → ℕ → ℕ → Prop)
    (hr : ∀ ⦃x y p q⦄, (p,q) ∈ E x y → ∃ c ∈ C, R c x y p q) :
    ∃ c ∈ C, ∃ D : Edges α, D ≤ E ∧
      countEdges E univ univ ≤ C.card * countEdges D univ univ ∧
      ∀ ⦃x y p q⦄, (p,q) ∈ D x y → R c x y p q := by
  let G : γ → Edges α :=
    fun c x y => (E x y).filter (fun z => R c x y z.1 z.2)
  have hrow (x y : α) : ((E x y).card:ℝ) ≤ ∑ c ∈ C, ((G c x y).card:ℝ) := by
    have hsub : E x y ⊆ C.biUnion (fun c => G c x y) := by
      rintro ⟨p,q⟩ he
      obtain ⟨c,hc,hp⟩ := hr he
      exact mem_biUnion.mpr ⟨c,hc,mem_filter.mpr ⟨he,hp⟩⟩
    exact_mod_cast (card_le_card hsub).trans card_biUnion_le
  have hsum : countEdges E univ univ ≤ ∑ c ∈ C, countEdges (G c) univ univ := by
    simp only [countEdges,Nat.cast_sum]
    conv_rhs => rw [sum_comm]
    refine sum_le_sum fun x _ => ?_
    rw [sum_comm]
    exact sum_le_sum fun y _ => hrow x y
  have hn : C.Nonempty := by
    by_contra h₀
    rw [not_nonempty_iff_eq_empty.mp h₀,sum_empty] at hsum
    exact h.not_ge hsum
  obtain ⟨c,hc,hm⟩ := C.exists_max_image (fun d => countEdges (G d) univ univ) hn
  refine ⟨c,hc,G c,fun _ _ => filter_subset ..,hsum.trans ?_,
    fun _ _ _ _ hp => (mem_filter.mp hp).2⟩
  simpa only [sum_const,nsmul_eq_mul] using sum_le_sum hm

/-- First fix the common label, then retain the directed crossing and
its mirror. The second other reverses both endpoint and labels. -/
theorem directed (h : 0 < countEdges E univ univ)
    (hb : Balanced E) (ho : ∀ ⦃x y p q⦄, (p,q) ∈ E x y → x ≠ y)
    (R : γ → α → α → ℕ → ℕ → Prop)
    (hr : ∀ ⦃x y p q⦄, (p,q) ∈ E x y → ∃ c ∈ C, R c x y p q) :
    ∃ c ∈ C, ∃ σ : α → Bool, ∃ F : Edges α, F ≤ E ∧ Balanced F ∧
      countEdges E univ univ ≤ 2*C.card * countEdges F univ univ ∧
      ∀ ⦃x y p q⦄, (p,q) ∈ F x y →
        (σ x = false ∧ σ y = true ∧ R c x y p q) ∨
        (σ y = false ∧ σ x = true ∧ R c y x q p) := by
  obtain ⟨c,hc,D,hD,hd,hp⟩ := pigeonhole E h R hr
  obtain ⟨σ,F,hF,hf,hm,hr⟩ := symmetrize hb hD (fun x y _ _ he => ho (hD x y he))
  refine ⟨c,hc,σ,F,hF,hf,?_,?_⟩
  · linarith [mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg C.card)]
  intro x y p q he
  rcases hr he with ⟨ha,hb,hd⟩|⟨ha,hb,hd⟩
  · exact Or.inl ⟨ha,hb,hp hd⟩
  · exact Or.inr ⟨ha,hb,hp hd⟩

end Chowla.Bipartition
end
end

-- Chowla.Bipartition.Raw
/-! # From directed identifications to one symmetric graph -/

noncomputable section
noncomputable section
open Finset

namespace Chowla.Bipartition
open Lift Lift.Poly PrimeTwist.Spectrum

variable {α γ ι : Type*} {E : Edges α} {x : α → ℝ} {P : Finset ℕ}
  {Y Q h K K' : ℝ} {i l : α} {p q d : ℕ}

/-- Either orientation is allowed to center its smooth estimate at the
first endpoint. An enlargement by a factor two contains both windows. -/
theorem nearby (hs : Positions E x P Y Q) (hh : 0 < h)
    (he : (p,q) ∈ E i l) :
    |h*x i/q - h*x l/p| ≤ h/Q := by
  obtain ⟨hp,hq⟩ := hs.labels he
  have h₁ := hs.qpos
  have h₂ := (hs.band _ hp).1
  have h₃ := (hs.band _ hq).1
  have hp' := h₁.trans_le h₂
  have hq' := h₁.trans_le h₃
  have hloc := hs.loc he
  rw [show h*x i/q - h*x l/p = h * (p*x i - q*x l) / (p*q) by field_simp,
    abs_div,abs_mul,abs_of_pos hh,abs_of_pos (mul_pos hp' hq')]
  rw [div_le_div_iff₀ (by positivity) h₁,mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul (by linarith) h₃ h₁.le hp'.le) hh.le

variable [Fintype ι]

/-- Information supplied by one directed edge. The two vertex maps are
evaluated at opposite sides of the cut. -/
def DirectedEdge (B : Bracket ι) (d b : ℕ)
    (v : Bool → α → ℕ → ι → ℝ) (z : Bool → α → ℕ → ℝ) (x : α → ℝ)
    (Q h K : ℝ) (i l : α) (p q : ℕ) : Prop :=
  ∃ c D, Nonempty (RawEdge B d b (v false i) (v true l) (z false i) (z true l)
    p q c D K (h*x i/q) (h/Q))

variable [Fintype α] {C : Finset γ} {B : Bracket ι} {b : γ → ℕ}
  {v : γ → Bool → α → ℕ → ι → ℝ} {z : γ → Bool → α → ℕ → ℝ}

/-- An entire vertex family after the change of coordinates on the
right side of the directed cut. No consistency of the initial color
choices in opposite directions is required. -/
theorem selectRaw (hs : Positions E x P Y Q) (hb : Balanced E)
    (ho : ∀ ⦃i l p q⦄, (p,q) ∈ E i l → i ≠ l)
    (hc : 0 < countEdges E univ univ) (hh : 0 < h) (hK : 0 ≤ K)
    (h₁ : K ≤ K') (h₂ : reverseCost d K ≤ K')
    (he : ∀ ⦃i l p q⦄, (p,q) ∈ E i l → ∃ a ∈ C,
      DirectedEdge B d (b a) (v a) (z a) x Q h K i l p q) :
    ∃ a ∈ C, ∃ σ : α → Bool, ∃ F : Edges α, F ≤ E ∧ Balanced F ∧
      countEdges E univ univ ≤ 2*C.card * countEdges F univ univ ∧
      Raw B d (b a) F x (fun i => v a (σ i) i) (fun i => z a (σ i) i) Q h K' := by
  let R (a : γ) := DirectedEdge B d (b a) (v a) (z a) x Q h K
  obtain ⟨a,ha,σ,F,hF,hb',hn,hr⟩ := directed hc hb ho R he
  refine ⟨a,ha,σ,F,hF,hb',hn,?_⟩
  intro i l p q hw
  rcases hr hw with ⟨hi,hl,c,D,⟨e⟩⟩|⟨hl,hi,c,D,⟨e⟩⟩
  · simp only [hi,hl]
    exact ⟨c,D,⟨e.weaken h₁⟩⟩
  · simp only [hi,hl]
    have hm := nearby hs hh (hF i l hw)
    exact ⟨-c,-D,⟨e.inverse hK (div_pos hh hs.qpos) hm h₂⟩⟩

end Chowla.Bipartition
end
end

-- Chowla.Bipartition.Enlarge
/-! # Converting the physical edge center to the graph normalization -/

noncomputable section
noncomputable section

namespace Chowla.Bipartition
open Lift Lift.Poly PrimeTwist.Spectrum MarkedGraph

def dilationCost (d : ℕ) := windowCost d * (((d:ℝ)+1)*100)^d

theorem graph_window (h u q : ℕ) (hh : 0 < h) :
    (100*(h:ℝ))*position h u/q = (u:ℝ)/q := by
  have hp : 0 < 100*(h:ℝ) := by positivity
  rw [position,mul_div_cancel₀ _ hp.ne']

variable {ι : Type*} [Fintype ι] {B : Bracket ι}
    {d b h u p q : ℕ} {vx vy : ℕ → ι → ℝ} {zx zy : ℕ → ℝ}
    {c : ℕ → ι → ℤ} {D : ℕ → ℤ} {K K' Q : ℝ}

def widen (e : RawEdge B d b vx vy zx zy p q c D K ((u:ℝ)/q) (MarkedGraph.width h Q))
    (hh : 0 < h) (hq : 0 < Q) (hK : 0 ≤ K) (hu : dilationCost d * K ≤ K') :
    RawEdge B d b vx vy zx zy p q c D K'
      ((100*(h:ℝ))*position h u/q) ((100*(h:ℝ))/Q) := by
  have hr : 0 < MarkedGraph.width h Q := by unfold MarkedGraph.width; positivity
  have he (t : ℝ) (ht : |t - (100*(h:ℝ))*position h u/q| ≤ (100*(h:ℝ))/Q) :
      |t - (u:ℝ)/q| ≤ 100 * MarkedGraph.width h Q := by
    rw [graph_window h u q hh] at ht
    rwa [MarkedGraph.width,← mul_div_assoc]
  have hcost : windowCost d * K * (((d:ℝ)+1)*100)^d ≤ K' := by
    rw [mul_right_comm]
    exact hu
  refine ⟨e.e,e.g,e.edeg,e.gdeg,?_,?_,e.horizontal,e.central⟩
  · intro t ht i
    exact (window_extension (e.edeg i) hK hr (fun s hs => e.esmall s hs i)
      (he t ht) (by norm_num)).trans hcost
  · intro t ht
    exact (window_extension e.gdeg hK hr e.gsmall
      (he t ht) (by norm_num)).trans hcost

end Chowla.Bipartition
end
end

-- Chowla.Bipartition.Coefficients
/-! # Coefficients of a central bracket

All sums are truncated at their indicated degrees. Doubling the degree
retains every coefficient of a bracket of two horizontal coordinates.
-/

noncomputable section
noncomputable section
open Finset

namespace Chowla.Lift.Poly
open PrimeTwist.Spectrum

variable {ι : Type*} [Fintype ι]

def pad {R : Type*} [Zero R] (d : ℕ) (a : ℕ → R) (n : ℕ) : R :=
  if n ≤ d then a n else 0

def collect {R : Type*} [AddCommMonoid R] (d : ℕ) (w : ℕ → ℕ → R) (n : ℕ) :=
  ∑ i ∈ range (d+1), ∑ j ∈ range (d+1), if i+j = n then w i j else 0

theorem eval_pad (d : ℕ) (a : ℕ → ℝ) (t : ℝ) :
    coeffEval (2*d) (pad d a) t = coeffEval d a t := by
  have hs : range (d+1) ⊆ range (2*d+1) := range_mono (by omega)
  unfold coeffEval
  rw [← sum_subset hs (f := fun n => pad d a n * t^n) (by
    intro n _ hn
    simp only [mem_range] at hn
    simp [pad,show ¬ n ≤ d by omega])]
  apply sum_congr rfl
  intro n hn
  simp [pad,Nat.le_of_lt_succ (mem_range.mp hn)]

theorem eval_collect (d : ℕ) (w : ℕ → ℕ → ℝ) (t : ℝ) :
    coeffEval (2*d) (collect d w) t =
      ∑ i ∈ range (d+1), ∑ j ∈ range (d+1), w i j * t^(i+j) := by
  simp only [coeffEval,collect,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j hj => ?_
  have h : i+j ∈ range (2*d+1) := by
    rw [mem_range] at hi hj ⊢
    omega
  simp [ite_mul,h]

theorem eval_form (B : Bracket ι) (d : ℕ) (x y : ℕ → ι → ℝ) (t : ℝ) :
    coeffEval (2*d) (collect d (fun i j => B.apply (x i) (y j))) t =
    B.apply (vectorEval d x t) (vectorEval d y t) := by
  rw [eval_collect,B.flip (vectorEval d x t),B.eval_vector,← sum_neg_distrib]
  refine sum_congr rfl fun i hi => ?_
  rw [B.flip (vectorEval d y t),B.eval_vector,neg_mul,neg_neg,sum_mul]
  refine sum_congr rfl fun j hj => ?_
  rw [pow_add]
  ring

theorem eval_sub (d : ℕ) (f g : ℕ → ℝ) (t : ℝ) :
    coeffEval d (fun n => f n - g n) t = coeffEval d f t - coeffEval d g t := by
  simp only [coeffEval,sub_mul,sum_sub_distrib]

theorem eval_scale (d : ℕ) (b : ℝ) (f : ℕ → ℝ) (t : ℝ) :
    coeffEval d (fun n => b * f n) t = b * coeffEval d f t := by
  simp only [coeffEval,mul_sum,mul_assoc]

end Chowla.Lift.Poly
end
end

-- Chowla.Bipartition.Normal
/-! # Removing the integral horizontal transfer

The normalized polynomial is the homogeneous dilation by b followed by
right multiplication by the inverse of the horizontal polynomial R.
-/

noncomputable section
noncomputable section
open Finset

namespace Chowla.Lift.Poly
open PrimeTwist.Spectrum

variable {ι : Type*}

def normalVector (d b : ℕ) (v : ℕ → ι → ℝ) (R : ℕ → ι → ℤ) :
    ℕ → ι → ℝ :=
  fun n i => pad d (fun j => (b:ℝ) * v j i - R j i) n

def normalCenter [Fintype ι] (B : Bracket ι) (d b : ℕ)
    (v : ℕ → ι → ℝ) (z : ℕ → ℝ) (R : ℕ → ι → ℤ) : ℕ → ℝ :=
  fun n => pad d (fun j => (b:ℝ)^2 * z j) n -
    collect d (fun j l => B.apply ((b:ℝ) • v j) (fun i => (R l i : ℝ))) n

theorem normalVector_eval (d b : ℕ) (v : ℕ → ι → ℝ) (R : ℕ → ι → ℤ) (t : ℝ) :
    vectorEval (2*d) (normalVector d b v R) t =
      (b:ℝ) • vectorEval d v t - rightVector d 1 R t := by
  funext i
  simp only [normalVector,vectorEval,rightVector,rightEval,Nat.cast_one,div_one,
    Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  rw [eval_pad,eval_sub,eval_scale]

theorem right_unit_eval (d : ℕ) (R : ℕ → ι → ℤ) (t : ℝ) :
    vectorEval d (fun l i => (R l i : ℝ)) t = rightVector d 1 R t := by
  funext i
  simp only [vectorEval,rightVector,rightEval,Nat.cast_one,div_one]

theorem normalCenter_eval [Fintype ι] (B : Bracket ι) (d b : ℕ)
    (v : ℕ → ι → ℝ) (z : ℕ → ℝ) (R : ℕ → ι → ℤ) (t : ℝ) :
    coeffEval (2*d) (normalCenter B d b v z R) t =
      (b:ℝ)^2 * coeffEval d z t - B.apply ((b:ℝ) • vectorEval d v t)
        (rightVector d 1 R t) := by
  unfold normalCenter
  rw [eval_sub,eval_pad,eval_scale,
    eval_form B d (fun j => (b:ℝ) • v j) (fun l i => (R l i : ℝ))]
  have hx : vectorEval d (fun j => (b:ℝ) • v j) t = (b:ℝ) • vectorEval d v t := by
    funext i
    simp only [vectorEval,Pi.smul_apply,smul_eq_mul]
    rw [eval_scale]
  rw [hx,right_unit_eval]

end Chowla.Lift.Poly
end
end

-- Chowla.Bipartition.Integer
/-! # The integral right factor after normalization -/

noncomputable section
noncomputable section
open Finset

namespace Chowla.Lift.Poly
open PrimeTwist.Spectrum

variable {ι : Type*} {b₀ b : ℕ}

def stretch (p : ℕ) (R : ℕ → ι → ℤ) : ℕ → ι → ℤ :=
  fun j i => (p:ℤ)^j * R j i

theorem stretch_eval (d p : ℕ) (R : ℕ → ι → ℤ) (t : ℝ) :
    rightVector d 1 (stretch p R) t = rightVector d 1 R (p*t) := by
  funext i
  simp only [rightVector,rightEval,coeffEval,stretch,Nat.cast_one,div_one,Int.cast_mul,
    Int.cast_pow,Int.cast_natCast,mul_pow]
  refine sum_congr rfl fun j _ => ?_
  ring

theorem denominator_clear (hb₀ : 0 < b₀) (hd : b₀ ∣ b) :
    ((b / b₀:ℕ):ℝ) = b / (b₀:ℝ) := by
  rw [eq_div_iff (by positivity)]
  exact_mod_cast Nat.div_mul_cancel hd

theorem coefficient_clear (hb₀ : 0 < b₀) (hd : b₀ ∣ b)
    (d : ℕ) (D : ℕ → ℤ) (t : ℝ) :
    rightEval d (fun n => ((b / b₀:ℕ):ℤ)*D n) t =
      (b:ℝ)*(rightEval d D t / b₀) := by
  simp only [rightEval,Int.cast_mul,Int.cast_natCast,denominator_clear hb₀ hd]
  rw [eval_scale]
  ring

def clearHorizontal (b b₀ : ℕ) (c : ℕ → ι → ℤ) : ℕ → ι → ℤ :=
  fun n i => ((b / b₀:ℕ):ℤ) * c n i

theorem horizontal_clear (hb₀ : 0 < b₀) (hd : b₀ ∣ b)
    (d : ℕ) (c : ℕ → ι → ℤ) (t : ℝ) :
    rightVector d 1 (clearHorizontal b b₀ c) t = (b:ℝ) • rightVector d b₀ c t := by
  funext i
  simp only [rightVector,clearHorizontal,Nat.cast_one,div_one,Pi.smul_apply,smul_eq_mul]
  exact coefficient_clear hb₀ hd d (fun j => c j i) t

theorem right_pad (d : ℕ) (a : ℕ → ℤ) (t : ℝ) :
    rightEval (2*d) (pad d a) t = rightEval d a t := by
  have he : (fun n => ((pad d a n:ℤ):ℝ)) = pad d (fun n => (a n:ℝ)) := by
    ext n
    simp [pad]
  rw [rightEval,he,eval_pad]
  rfl

theorem right_sub (d : ℕ) (f g : ℕ → ℤ) (t : ℝ) :
    rightEval d (fun n => f n - g n) t = rightEval d f t - rightEval d g t := by
  simp only [rightEval,Int.cast_sub,eval_sub]

theorem right_add (d : ℕ) (f g : ℕ → ℤ) (t : ℝ) :
    rightEval d (fun n => f n + g n) t = rightEval d f t + rightEval d g t := by
  simp only [rightEval,coeffEval,Int.cast_add,add_mul,sum_add_distrib]

variable [Fintype ι]

def intForm (B : Bracket ι) (d : ℕ) (x y : ℕ → ι → ℤ) : ℕ → ℤ :=
  collect d fun a b => ∑ j, (∑ i, B.M i j * x a i) * y b j

theorem intForm_eval (B : Bracket ι) (d : ℕ) (x y : ℕ → ι → ℤ) (t : ℝ) :
    rightEval (2*d) (intForm B d x y) t =
      B.apply (rightVector d 1 x t) (rightVector d 1 y t) := by
  let u (a : ℕ) (i : ι) := (x a i:ℝ)
  let v (a : ℕ) (i : ι) := (y a i:ℝ)
  have he : (fun n => (intForm B d x y n:ℝ)) =
      collect d (fun a b => B.apply (u a) (v b)) := by
    ext n
    simp [intForm,collect,Bracket.apply,u,v]
  rw [rightEval,he,eval_form]
  unfold u v
  rw [right_unit_eval,right_unit_eval]

def clearedCenter (B : Bracket ι) (d b b₀ p q : ℕ)
    (c : ℕ → ι → ℤ) (D : ℕ → ℤ) (Rx Ry : ℕ → ι → ℤ) : ℕ → ℤ :=
  let a := clearHorizontal b b₀ c
  let x := stretch q Rx
  let y := stretch p Ry
  fun n => pad d (fun j => ((b^2 / b₀:ℕ):ℤ)*D j) n +
    intForm B d y a n - intForm B d y x n - intForm B d a x n

theorem clearedCenter_eval (hb₀ : 0 < b₀) (hd : b₀ ∣ b)
    (B : Bracket ι) (d p q : ℕ) (c : ℕ → ι → ℤ) (D : ℕ → ℤ)
    (Rx Ry : ℕ → ι → ℤ) (t : ℝ) :
    rightEval (2*d) (clearedCenter B d b b₀ p q c D Rx Ry) t =
      (b:ℝ)^2 * (rightEval d D t / b₀) +
      B.apply (rightVector d 1 Ry (p*t)) ((b:ℝ) • rightVector d b₀ c t) -
      B.apply (rightVector d 1 Ry (p*t)) (rightVector d 1 Rx (q*t)) -
      B.apply ((b:ℝ) • rightVector d b₀ c t) (rightVector d 1 Rx (q*t)) := by
  have h₂ : b₀ ∣ b^2 := dvd_pow hd (by decide)
  unfold clearedCenter
  simp only [right_sub,right_add,right_pad,intForm_eval,stretch_eval,horizontal_clear hb₀ hd,
    coefficient_clear hb₀ h₂,Nat.cast_pow]

end Chowla.Lift.Poly
end
end

-- Chowla.PrimeTwist.DegreeTrim
/-!
# Eliminating excess rational coefficients

If the coefficients above a target degree are integral, a bound on
a sufficiently long interval prevents any such coefficient from
being the leading term.
-/

noncomputable section

open Complex MeasureTheory Filter Topology
open scoped ArithmeticFunction.vonMangoldt Classical

namespace Chowla.PrimeTwist.Spectrum
open Finset
open scoped ComplexConjugate

open Chowla.Lift Polynomial

variable {d N : ℕ} {h c K : ℝ}

theorem trim_degree {p : ℝ[X]} (hd : p.natDegree ≤ N)
    (hc : ∀ i, d < i → i ≤ N → ∃ z : ℤ, p.coeff i = z)
    (hv : ∀ t : ℝ, |t-c| ≤ h → |p.eval t| ≤ K)
    (hr : max 1 (Poly.interpolation N * K) < h) :
    p.natDegree ≤ d := by
  by_contra! hne
  have hp : p ≠ 0 := by
    rintro rfl
    simp at hne
  have hh := (le_max_left _ _).trans_lt hr
  have hh₀ := zero_lt_one.trans hh
  obtain ⟨z, hz⟩ := hc p.natDegree hne hd
  have hz₀ : z ≠ 0 := by
    intro he
    rw [he, Int.cast_zero] at hz
    exact (leadingCoeff_ne_zero.mpr hp) hz
  have hz₁ : (1:ℝ) ≤ |(z:ℝ)| := by
    have hz' : (1:ℤ) ≤ |z| := by simpa using Int.add_one_le_of_lt (abs_pos.mpr hz₀)
    exact_mod_cast hz'
  have hu := Poly.translated_bound hd hh₀ hv hd
  rw [coeff_taylor_natDegree, ← coeff_natDegree, hz] at hu
  apply ((le_max_right _ _).trans_lt hr).not_ge
  have hn : 1 ≤ p.natDegree := by omega
  exact (show h ≤ h ^ p.natDegree by
      simpa only [pow_one] using pow_le_pow_right₀ hh.le hn).trans
    ((le_mul_of_one_le_left (by positivity) hz₁).trans hu)

/-- The same integral approximant truncated at degree d still works,
without change in the accuracy. -/
theorem trim_approximant {v : ℕ → ℝ} {D : ℕ → ℤ} (hd : d ≤ N)
    (hv : ∀ t : ℝ, |t-c| ≤ h → |coeffEval d v t - rightEval N D t| ≤ K)
    (hr : max 1 (Poly.interpolation N * K) < h) :
    ∀ t : ℝ, |t-c| ≤ h → |coeffEval d v t - rightEval d D t| ≤ K := by
  let p := Poly.series d v - Poly.series N (fun j => (D j : ℝ))
  have hp : p.natDegree ≤ N := (natDegree_sub_le _ _).trans
    (max_le ((Poly.series_degree _ _).trans hd) (Poly.series_degree _ _))
  have hc : ∀ i, d < i → i ≤ N → ∃ z : ℤ, p.coeff i = z := by
    intro i hi hi'
    refine ⟨-D i, ?_⟩
    rw [show p = _ from rfl, coeff_sub, Poly.series_coeff_all, ite_eq_right (not_le.mpr hi),
      Poly.series_coeff hi', zero_sub, Int.cast_neg]
  have he : ∀ t : ℝ, |t-c| ≤ h → |p.eval t| ≤ K := by
    simpa only [p, eval_sub, Poly.series_eval, rightEval] using hv
  have hh := trim_degree hp hc he hr
  have ht (t : ℝ) : p.eval t = coeffEval d v t - rightEval d D t := by
    rw [← Poly.eval_of_coeff hh]
    unfold rightEval coeffEval
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun i hi => by
      have hi' := Nat.le_of_lt_succ (mem_range.mp hi)
      rw [show p = _ from rfl, coeff_sub, Poly.series_coeff hi', Poly.series_coeff (hi'.trans hd),
        sub_mul]
  intro t htc
  rw [← ht]
  exact he t htc

variable {α : Type*} [Fintype α] {m : α → ℤ} {v : ℕ → α → ℝ}
  {R : ℕ → α → ℤ} {b : ℕ} {A : ℕ → ℤ}

theorem weighted_eval (d : ℕ) (m : α → ℤ) (v : ℕ → α → ℝ) (t : ℝ) :
    coeffEval d (fun j => ∑ i, (m i : ℝ) * v j i) t =
      ∑ i, (m i : ℝ) * vectorEval d v t i := by
  simp only [coeffEval, vectorEval, sum_mul, mul_sum, mul_assoc]
  rw [sum_comm]

theorem weighted_normal (d b : ℕ) (m : α → ℤ) (v : ℕ → α → ℝ)
    (R : ℕ → α → ℤ) (t : ℝ) :
    (∑ i, (m i : ℝ) * vectorEval (2*d) (Poly.normalVector d b v R) t i) =
      coeffEval d (fun j => ∑ i, (m i : ℝ) * ((b:ℝ)*v j i - R j i)) t := by
  rw [weighted_eval d m (fun j i => (b:ℝ)*v j i - R j i)]
  exact sum_congr rfl fun i _ => by
    simp only [vectorEval, Poly.normalVector, Poly.eval_pad]

theorem weighted_transfer (d b : ℕ) (m : α → ℤ) (v : ℕ → α → ℝ)
    (R : ℕ → α → ℤ) (A : ℕ → ℤ) (t : ℝ) :
    (b:ℝ) * (∑ i, (m i : ℝ) * vectorEval d v t i) -
      rightEval d (fun j => ∑ i, m i * R j i) t - rightEval d A t =
      coeffEval d (fun j => ∑ i, (m i : ℝ) * ((b:ℝ)*v j i - R j i)) t - rightEval d A t := by
  rw [← weighted_eval, ← Poly.eval_scale]
  unfold rightEval
  rw [← Poly.eval_sub]
  congr 2
  funext j
  rw [Int.cast_sum, mul_sum, ← sum_sub_distrib]
  exact sum_congr rfl fun i _ => by rw [Int.cast_mul]; ring

/-- Undo the dilation and the right horizontal translation, without
enlarging either the accuracy or the degree of the original orbit. -/
theorem undo_normal
    (hv : ∀ t : ℝ, |t-c| ≤ h →
      |(∑ i, (m i : ℝ) * vectorEval (2*d) (Poly.normalVector d b v R) t i) -
        rightEval (2*d) A t| ≤ K)
    (hr : max 1 (Poly.interpolation (2*d) * K) < h) :
    ∃ D : ℕ → ℤ, ∀ t : ℝ, |t-c| ≤ h →
      |(b:ℝ) * (∑ i, (m i : ℝ) * vectorEval d v t i) - rightEval d D t| ≤ K := by
  simp only [weighted_normal] at hv
  have he := trim_approximant (d := d) (by omega) hv hr
  refine ⟨fun j => (∑ i, m i * R j i) + A j, fun t ht => ?_⟩
  have hsum : rightEval d (fun j => (∑ i, m i * R j i) + A j) t =
      rightEval d (fun j => ∑ i, m i * R j i) t + rightEval d A t := by
    simp only [rightEval, coeffEval, Int.cast_add, add_mul, sum_add_distrib]
  rw [hsum, ← sub_sub, weighted_transfer d b m v R A t]
  exact he t ht

end Chowla.PrimeTwist.Spectrum
end

-- Chowla.Lift.Normalization
/-! # Uniform dilation on the surviving prescribed edges -/

noncomputable section

namespace Chowla.Lift

open Polynomial Finset
noncomputable section
namespace Poly

open Filter Chowla.PrimeTwist Chowla.PrimeTwist.Spectrum

variable {ι α : Type*} [Fintype ι]

/-- Output after applying the scalar theorem successively to every coordinate.
The entire graph and all coordinate changes are fixed before subsequent deletions. -/
def Normalized (B : Bracket ι) (d A b₀ : ℕ) (E : Edges α) (x : α → ℝ)
    (v : α → ℕ → ι → ℝ) (z : α → ℕ → ℝ) (Y Q h K : ℝ) : Prop :=
  ∃ (S : Finset α) (b : ℕ) (R : α → ℕ → ι → ℤ) (W : ι → ℝ),
    0 < b ∧ (b:ℝ) ≤ K ∧ b₀ ∣ b ∧
    Y * ((dyadicPrimes Q).card:ℝ)^2 ≤ K * countEdges E S S ∧
    (∀ i, |W i| ≤ Y^(d+3)) ∧
    (∀ i ∈ S, HorizontalControl W (2*d) A K h Y (x i) (normalVector d b (v i) (R i))) ∧
    ∀ ⦃i j p q⦄, i ∈ S → j ∈ S → (p,q) ∈ E i j →
      ∃ (c : ι → ℤ) (D : ℕ → ℤ), Nonempty (PolynomialEdge B (2*d)
        (normalVector d b (v i) (R i)) (normalVector d b (v j) (R j))
        (normalCenter B d b (v i) (z i) (R i)) (normalCenter B d b (v j) (z j) (R j))
        p q c D K (h*x i/q) (h/Q))

/-- The power loss depends only on the degree, dimension and requested chart radius. -/
def Normalization.{u,v} (r d A : ℕ) : Prop :=
  ∃ (C : ℕ) (c : ℝ), 0 < C ∧ 0 < c ∧
    ∀ᶠ Y : ℝ in atTop, ∀ Q : ℝ, Real.log Y ^ 1000000 ≤ Q → Q^3 ≤ Y →
      ∀ {α : Type u} {ι : Type v} [Fintype ι] [Fintype α] [DecidableEq α] [Nonempty α]
        {B : Bracket ι} {b₀ : ℕ} {E : Edges α} {x : α → ℝ}
        {v : α → ℕ → ι → ℝ} {z : α → ℕ → ℝ} {h T : ℝ},
        Fintype.card ι = r → Positions E x (dyadicPrimes Q) Y Q → Balanced E →
        2 ≤ T → T ≤ ((dyadicPrimes Q).card:ℝ)^c → Q^20 ≤ h →
        Y * ((dyadicPrimes Q).card:ℝ)^2 ≤ T * countEdges E univ univ →
        0 < b₀ → (b₀:ℝ) ≤ T → Raw B d b₀ E x v z Q h T →
        Normalized B d A b₀ E x v z Y Q h (T^C)

end Poly
end
end Chowla.Lift
end
