import Mathlib
import Conjectures.Erdos.SmoothTriplesExactSquareRootDensity.A005PrimeTwist
import Conjectures.Erdos.SmoothTriplesExactSquareRootDensity.A023Paths
import Conjectures.Erdos.SmoothTriplesExactSquareRootDensity.A025Paths

/-
SPDX-License-Identifier: Apache-2.0
Adapted for 4.36 and regrouped from the formalization of Brice Pouly's
affine correlation theorem by OpenAI Codex, Apache-2.0,
https://github.com/Vulkin-prog/affine-elliott-lean at 0ab1014590b5.
Includes work of Vlado Vojdanovski and Codex on ordinary Chowla correlations,
https://github.com/Vlado-V/ordinary-chowla at eb022d3b81880c295389e55757edebb56e03eb8d,
and the 4.36 Goldbach port, Apache-2.0. See upstream NOTICE and LICENSE.
-/

-- Chowla.Paths.Stable
/-! # Adaptive iteration through an arbitrary finite number of lifts -/

noncomputable section
noncomputable section
open Finset
namespace ArrayChowla.Paths

variable {α : Type*} [Fintype α] [DecidableEq α]
  {w C ε t d b B E e σ β : ℝ} {T G H : α → α → ℝ}
  {U W R : Finset α} {V : ℕ → Finset α}

/-- Stability data on the original restricted kernel. The width b is
fixed once for all stages. B is the total permitted outer loss. -/
structure Stable (w C ε t d b B σ β : ℝ) (T : α → α → ℝ)
    (U W : Finset α) (V : ℕ → Finset α) : Prop where
  design : Design w T U W V t d σ (3 * β / 4)
  majorant : Majorant w C ε T
  budget : Budget w C ε d b B
  loss : 16 * (B + 2 * b) ≤ β

namespace Stable

variable (h : Stable w C ε t d b B σ β T U W V)

include h

theorem alive (st : State w d b E T G R) (he : E ≤ B) :
    Design w G (U \ R) (W \ R) (fun i => V i \ R) (t / 2) (d / 2) σ (β / 2) :=
  h.design.survive st
    (by linarith [h.budget.small h.majorant.Cpos, h.budget.bpos, h.design.small])
    (by linarith [h.loss])

theorem advance (st : State w d b E T G R) (hh : Bounds w H) (hle : ∀ x y, H x y ≤ G x y)
    (hc : edges w G univ univ - edges w H univ univ ≤ e) (he : E + e ≤ B) :
    ∃ S : Finset α, R ⊆ S ∧ State w d b (E + e) T (survivors H S) S ∧
      d * mass w S ≤ 8 * (E + e) ∧
      Design w (survivors H S) (U \ S) (W \ S) (fun i => V i \ S)
        (t / 2) (d / 2) σ (β / 2) := by
  obtain ⟨S,hS,hst⟩ := st.update h.design.bounds h.majorant hh hle hc (h.budget.tight he)
  exact ⟨S,hS,hst,hst.sharp,h.alive hst he⟩

/-- The predicate P can carry the frequencies or central comparisons through
the iteration. At a given stage they need only be preserved after arbitrary
further restrictions to subsets of vertices. -/
theorem iterate (P : ℕ → (α → α → ℝ) → Finset α → Prop)
    (h₀ : P 0 T ∅) (n : ℕ) (he : 0 ≤ e) (hn : n * e ≤ B)
    (lift : ∀ j < n, ∀ G R, P j G R →
      Design w G (U \ R) (W \ R) (fun i => V i \ R) (t / 2) (d / 2) σ (β / 2) →
      ∃ H, Bounds w H ∧ (∀ x y, H x y ≤ G x y) ∧
        edges w G univ univ - edges w H univ univ ≤ e ∧
        ∀ S, R ⊆ S → P (j+1) (survivors H S) S) :
    ∃ G R, P n G R ∧ State w d b (n * e) T G R ∧ d * mass w R ≤ 8 * (n * e) ∧
      Design w G (U \ R) (W \ R) (fun i => V i \ R) (t / 2) (d / 2) σ (β / 2) := by
  have cap (j : ℕ) (hj : j ≤ n) : j * e ≤ B :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj) he).trans hn
  have aux (j : ℕ) (hj : j ≤ n) : ∃ G R, P j G R ∧ State w d b (j * e) T G R := by
    induction j with
    | zero =>
      refine ⟨T, ∅, h₀, ?_⟩
      simpa using (State.initial h.design.bounds h.budget.dpos.le h.budget.bpos)
    | succ i ih =>
      have hi : i ≤ n := Nat.le_of_succ_le hj
      obtain ⟨G,R,hp,st⟩ := ih hi
      obtain ⟨H,hh,hle,hc,hl⟩ := lift i hj G R hp (h.alive st (cap i hi))
      have hc' := cap (i+1) hj
      rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul] at hc' ⊢
      obtain ⟨S,hrs,st',_,_⟩ := h.advance st hh hle hc hc'
      exact ⟨_, S, hl S hrs, st'⟩
  obtain ⟨G,R,hp,st⟩ := aux n le_rfl
  exact ⟨G,R,hp,st,st.sharp,h.alive st hn⟩

end Stable
end ArrayChowla.Paths
end
end

-- Chowla.Paths.Four
/-! # The four-step path lemma for the original graph

The retained high-degree set is used as the set of permitted endpoints.
Intermediate vertices can run over the original graph, since the later
layer restriction controls exactly the paths that leave the selected layers.
-/

noncomputable section
noncomputable section
open Finset
namespace ArrayChowla.Paths

variable {α : Type*} [Fintype α] {T : α → α → ℝ} {w d C ε r κ σ v h : ℝ}

theorem edges_two_rect (h : Bounds w T) (s t : Finset α) :
    edges w (two w T) s t = avg w univ (fun z => deg w T z s * deg w T z t) := by
  unfold edges
  simp_rw [deg_two h]
  unfold step
  rw [avg_comm w s univ (fun x z => T x z * deg w T z t)]
  exact avg_congr fun z _ => (avg_congr fun x _ =>
    congrArg (· * deg w T z t) (h.symm x z)).trans (avg_mul _ _ _ _)

theorem two_mass_lower (ht : Bounds w T) (hm : 0 < mass w (univ : Finset α))
    {A : Finset α} (hd : 0 ≤ d)
    (he : 2 * d * mass w (univ : Finset α) ≤ edges w T A A) :
    4 * d ^ 2 * mass w (univ : Finset α) ≤ edges w (two w T) A A := by
  have he' := he.trans (ht.edges_mono (subset_univ A) (Subset.refl _))
  have hs := pow_le_pow_left₀ (mul_nonneg (by positivity) hm.le) he' 2
  have hc := hs.trans (avg_sq_le w univ (fun x => deg w T x A))
  rw [edges_two_rect ht]
  simp only [sq] at hc
  exact le_of_mul_le_mul_left (by linarith) hm

theorem dense_endpoint (ht : Bounds w T) (hw : 0 < w) (hcomp : Majorant w C ε T)
    (hm : 0 < mass w (univ : Finset α)) (hd : 0 < d) (he : ε ≤ d)
    (hr : r ^ 2 ≤ d ^ 2)
    (hdens : 8 * d * mass w (univ : Finset α) ≤ edges w T univ univ) :
    ∃ A : Finset α, d ^ 3 / C ≤ edges w (two w T) A A - r ^ 2 * mass w A ∧
      ∀ x ∈ A, d ≤ deg w T x A := by
  obtain ⟨A, _, hA, hdeg⟩ := prune ht hw hd.le univ
  have hm' : d ≤ C * mass w (univ : Finset α) := by
    apply le_of_mul_le_mul_right _ hm
    linarith [hcomp.square ht.hw univ, mul_le_mul_of_nonneg_right he hm.le, mul_pos hd hm]
  have hC : 0 < C := lt_of_lt_of_le zero_lt_one hcomp.Cpos
  have hl : d ^ 3 / C ≤ d ^ 2 * mass w (univ : Finset α) := by
    rw [div_le_iff₀ hC]
    linarith [mul_le_mul_of_nonneg_left hm' (sq_nonneg d)]
  have hl' := two_mass_lower (A := A) ht hm hd.le (by linarith [mul_pos hd hm])
  refine ⟨A, ?_, hdeg⟩
  have hr' := mul_le_mul hr (mass_mono ht.hw (subset_univ A)) (mass_nonneg ht.hw _) (sq_nonneg _)
  linarith [mul_nonneg (sq_nonneg d) hm.le]

/-- Explicit forms of the two thresholds in the path lemma. The first is
independent of the test-set threshold σ. -/
def kappa (C d : ℝ) := (d ^ 3 / C) ^ 2 / (8 * (2 + 4 * C) ^ 2)

def pairThreshold (κ σ : ℝ) := κ * σ ^ 2 / 100

def pathThreshold (κ σ : ℝ) := (κ * pairThreshold κ σ * σ ^ 2 / 8) ^ 2 / 2

theorem kappa_pos (hc : 0 < C) (hd : 0 < d) : 0 < kappa C d := by
  unfold kappa; positivity

theorem pairThreshold_pos (hk : 0 < κ) (hs : 0 < σ) : 0 < pairThreshold κ σ := by
  unfold pairThreshold; positivity

theorem pathThreshold_pos (hk : 0 < κ) (hs : 0 < σ) : 0 < pathThreshold κ σ := by
  unfold pathThreshold
  have := pairThreshold_pos hk hs
  positivity

theorem kappa_eq (hc : 0 < C) (d : ℝ) :
    (4 * kappa C d + 4 * kappa C d) * (2 + 4 * C) ^ 2 = (d ^ 3 / C) ^ 2 := by
  unfold kappa
  have hp : 8 * (2 + 4 * C) ^ 2 ≠ 0 := by positivity
  linarith [div_mul_cancel₀ ((d ^ 3 / C) ^ 2) hp]

/-- A.25. Every vertex of the returned set also has degree at least d.
Taking d = δ/8 gives the density normalization of the manuscript. -/
theorem four_step (ht : Bounds w T) (hw : 0 < w) (hcomp : Majorant w C ε T)
    (hm0 : 0 < mass w (univ : Finset α)) (hm : mass w (univ : Finset α) ≤ 2)
    (hd : 0 < d) (hdens : 8 * d * mass w (univ : Finset α) ≤ edges w T univ univ)
    (hr : 0 < r) (hrd : r ^ 2 ≤ d ^ 2) (he : ε ≤ d)
    (he₁ : 2 * ε ≤ r ^ 2) (he₂ : 8 * C * ε ≤ r ^ 4) (hs : 0 < σ)
    (he₃ : 64 * C * r ^ 2 ≤ kappa C d * pairThreshold (kappa C d) σ * σ ^ 2) :
    ∃ U : Finset α, kappa C d ≤ mass w U ∧ (∀ x ∈ U, d ≤ deg w T x univ) ∧
      PathBound w T U σ (pathThreshold (kappa C d) σ) := by
  classical
  have hc : 0 < C := lt_of_lt_of_le zero_lt_one hcomp.Cpos
  have hk := kappa_pos hc hd
  obtain ⟨A, hA, hdeg⟩ := dense_endpoint ht hw hcomp hm0 hd he hrd hdens
  let F := frameOfSymmetric hw ht.symm
  have hvs : 100 * pairThreshold (kappa C d) σ ≤ kappa C d * σ ^ 2 := by
    unfold pairThreshold; linarith
  obtain ⟨U,hU,hU',hp⟩ := F.paths ht hcomp hm A hr he₁ he₂ (by positivity) hA
    hk hk.le (kappa_eq hc d).le hs (pairThreshold_pos hk hs).le hvs he₃
  exact ⟨U, hU', fun x hx => (hdeg x (hU hx)).trans (ht.deg_mono x (subset_univ A)), hp⟩

end ArrayChowla.Paths
end
end

-- Chowla.Paths.Prepare
/-! # Finite construction of the subgraph for polynomial and central lifting -/

noncomputable section
noncomputable section
open Finset
namespace ArrayChowla.Paths

/-- The pruning threshold between the two distinguished sides. -/
def side (C d : ℝ) := d * kappa C d / 100

/-- Normalized four-step path bound. -/
def beta (C d σ : ℝ) := pathThreshold (kappa C d) σ

/-- The threshold for each successive layer. -/
def floorDeg (C d σ : ℝ) := min (side C d) (beta C d σ / 1000)

/-- The upper endpoint of the small region in the initial segment argument. -/
def width (C d σ : ℝ) := floorDeg C d σ / (8 * C)

/-- Numerical input to the finite construction. -/
structure Admissible (w C ε d σ r B : ℝ) : Prop where
  dpos : 0 < d
  sigpos : 0 < σ
  rpos : 0 < r
  small : r ^ 2 ≤ d ^ 2
  base : ε ≤ d
  noise : 2 * ε ≤ r ^ 2
  trace : 8 * C * ε ≤ r ^ 4
  cutError : 64 * C * r ^ 2 ≤ kappa C d * pairThreshold (kappa C d) σ * σ ^ 2
  atom : w ≤ width C d σ
  pruneNoise : 8 * ε ≤ floorDeg C d σ
  cap : 8 * B ≤ floorDeg C d σ * width C d σ
  loss : B ≤ floorDeg C d σ

variable {w C ε d σ r B : ℝ}

theorem side_pos (hc : 0 < C) (hd : 0 < d) : 0 < side C d :=
  div_pos (mul_pos hd (kappa_pos hc hd)) (by norm_num)

theorem beta_pos (hc : 0 < C) (hd : 0 < d) (hs : 0 < σ) : 0 < beta C d σ :=
  pathThreshold_pos (kappa_pos hc hd) hs

theorem floorDeg_pos (hc : 0 < C) (hd : 0 < d) (hs : 0 < σ) :
    0 < floorDeg C d σ :=
  lt_min (side_pos hc hd) (div_pos (beta_pos hc hd hs) (by norm_num))

theorem width_mul (hc : 0 < C) (d σ : ℝ) : 8 * C * width C d σ = floorDeg C d σ := by
  exact mul_div_cancel₀ _ (by positivity : 8 * C ≠ 0)

theorem floorDeg_beta (C d σ : ℝ) : 1000 * floorDeg C d σ ≤ beta C d σ := by
  have h : floorDeg C d σ ≤ beta C d σ / 1000 := min_le_right _ _
  linarith

theorem Admissible.budget (h : Admissible w C ε d σ r B) (hc : 0 < C) :
    Budget w C ε (floorDeg C d σ) (width C d σ) B := by
  have hd := floorDeg_pos hc h.dpos h.sigpos
  have hw : 0 < width C d σ := div_pos hd (by positivity)
  exact ⟨hd, hw.le, h.atom, (width_mul hc d σ).le, h.pruneNoise, h.cap⟩

/-- A.25–A.26. Build all distinguished sets and the fixed induced graph
before any outer deletions. Stable.iterate accepts adaptive choices of
the subsequent subgraphs, with the single total budget B. -/
theorem prepare {α : Type*} [Fintype α] [DecidableEq α] {T : α → α → ℝ}
    (ht : Bounds w T) (hw : 0 < w) (hcomp : Majorant w C ε T)
    (hm0 : 0 < mass w (univ : Finset α)) (hm : mass w (univ : Finset α) ≤ 2)
    (hdens : 8 * d * mass w (univ : Finset α) ≤ edges w T univ univ)
    (hs : Admissible w C ε d σ r B) :
    ∃ U W : Finset α, let V := layer w T (floorDeg C d σ) (U ∪ W)
      Stable w C ε (side C d) (floorDeg C d σ) (width C d σ) B σ (beta C d σ)
        (cut T (V 4)) U W V := by
  obtain ⟨A,ha,hdeg,hpaths⟩ := four_step ht hw hcomp hm0 hm hs.dpos hdens
    hs.rpos hs.small hs.base hs.noise hs.trace hs.sigpos hs.cutError
  have hc : 0 < C := zero_lt_one.trans_le hcomp.Cpos
  have ht0 := side_pos hc hs.dpos
  have hsmall : 5 * side C d ≤ d * kappa C d := by unfold side at ht0 ⊢; linarith
  obtain ⟨U,hU,W,_,hu,hw',huw,hwu⟩ := bipartite ht hw hm hs.dpos.le ht0.le ha hdeg hsmall
  have hp : PathBound w T U σ (beta C d σ) :=
    fun s hs' t ht' => hpaths s (hs'.trans hU) t (ht'.trans hU)
  have hb := hs.budget hc
  have hdb : 32 * floorDeg C d σ ≤ beta C d σ := by
    linarith [floorDeg_beta C d σ,hb.dpos]
  have hdt : floorDeg C d σ ≤ side C d := min_le_left _ _
  refine ⟨U, W, build_design ht hm hb.dpos hdt hdb hu hw' huw hwu hp,
    hcomp.mono (cut_le ht _), hb, ?_⟩
  linarith [hb.small hcomp.Cpos, hb.dpos, hs.loss, floorDeg_beta C d σ]

end ArrayChowla.Paths
end
end

-- Chowla.Paths.Powers
/-! # Polynomial dependence on the input density

For a cutoff σ ≥ A dᵏ the graph gives a path lower bound of order
d^(24 + 8k), and the common error budget may be taken of order
d^(48 + 16k). Constants here are independent of d, σ and the graph.
-/

noncomputable section
noncomputable section
namespace ArrayChowla.Paths

/-- The density and lower bound on the two test-set masses. -/
structure Range (A : ℝ) (k : ℕ) (d σ : ℝ) : Prop where
  dpos : 0 < d
  dle : d ≤ 1
  sig : A * d ^ k ≤ σ

/-- A uniform lower bound, indexed by its exponent in d. -/
def PowerBound (A : ℝ) (k n : ℕ) (f : ℝ → ℝ → ℝ) : Prop :=
  ∃ a : ℝ, 0 < a ∧ ∀ d σ, Range A k d σ → a * d ^ n ≤ f d σ

namespace PowerBound

variable {A : ℝ} {k m n : ℕ} {f g : ℝ → ℝ → ℝ}

theorem nonneg (h : PowerBound A k n f) {d σ : ℝ} (hR : Range A k d σ) :
    0 ≤ f d σ := by
  obtain ⟨a,ha,h⟩ := h
  exact (mul_nonneg ha.le (pow_nonneg hR.dpos.le _)).trans (h _ _ hR)

theorem base (A : ℝ) (k : ℕ) : PowerBound A k 1 (fun d _ => d) :=
  ⟨1, zero_lt_one, fun d _ _ => by simp⟩

theorem sigma (hA : 0 < A) (k : ℕ) : PowerBound A k k (fun _ σ => σ) :=
  ⟨A,hA,fun _ _ hR => hR.sig⟩

theorem weaken {m : ℕ} (h : PowerBound A k n f) (hn : n ≤ m) :
    PowerBound A k m f := by
  obtain ⟨a,ha,h⟩ := h
  refine ⟨a,ha,?_⟩
  intro d σ hR
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hR.dpos.le hR.dle hn) ha.le).trans
    (h d σ hR)

theorem mul (hf : PowerBound A k m f) (hg : PowerBound A k n g) :
    PowerBound A k (m + n) (fun d σ => f d σ * g d σ) := by
  obtain ⟨a,ha,h₁⟩ := hf
  obtain ⟨b,hb,h₂⟩ := hg
  refine ⟨a*b,mul_pos ha hb,?_⟩
  intro d σ hR
  rw [pow_add, mul_mul_mul_comm]
  exact mul_le_mul (h₁ d σ hR) (h₂ d σ hR) (mul_nonneg hb.le (pow_nonneg hR.dpos.le n))
    ((mul_nonneg ha.le (pow_nonneg hR.dpos.le m)).trans (h₁ d σ hR))

theorem pow (hf : PowerBound A k m f) (n : ℕ) :
    PowerBound A k (m * n) (fun d σ => f d σ ^ n) := by
  obtain ⟨a,ha,h⟩ := hf
  refine ⟨a ^ n,pow_pos ha n,?_⟩
  intro d σ hR
  rw [pow_mul, ← mul_pow]
  exact pow_le_pow_left₀ (mul_nonneg ha.le (pow_nonneg hR.dpos.le _)) (h d σ hR) _

theorem div (hf : PowerBound A k m f) {b : ℝ} (hb : 0 < b) :
    PowerBound A k m (fun d σ => f d σ / b) := by
  obtain ⟨a,ha,h⟩ := hf
  refine ⟨a / b,div_pos ha hb,?_⟩
  intro d σ hR
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (h d σ hR) hb.le

theorem min (hf : PowerBound A k n f) (hg : PowerBound A k n g) :
    PowerBound A k n (fun d σ => Min.min (f d σ) (g d σ)) := by
  obtain ⟨a,ha,h₁⟩ := hf
  obtain ⟨b,hb,h₂⟩ := hg
  refine ⟨Min.min a b,lt_min ha hb,?_⟩
  intro d σ hR
  have hp := pow_nonneg hR.dpos.le n
  exact le_min ((mul_le_mul_of_nonneg_right (min_le_left a b) hp).trans (h₁ d σ hR))
    ((mul_le_mul_of_nonneg_right (min_le_right a b) hp).trans (h₂ d σ hR))

theorem cast (hf : PowerBound A k m f) (he : m = n) : PowerBound A k n f := he ▸ hf

end PowerBound

variable {A C : ℝ} {k : ℕ}

theorem bound_kappa (A : ℝ) (k : ℕ) (hc : 0 < C) :
    PowerBound A k 6 (fun d _ => kappa C d) :=
  ((((PowerBound.base A k).pow 3).div hc).pow 2).div
    (show 0 < 8 * (2 + 4 * C) ^ 2 by positivity)

theorem bound_side (A : ℝ) (k : ℕ) (hc : 0 < C) :
    PowerBound A k 7 (fun d _ => side C d) :=
  ((PowerBound.base A k).mul (bound_kappa A k hc)).div (show (0:ℝ) < 100 by norm_num)

def reachScale (C d σ : ℝ) := kappa C d * pairThreshold (kappa C d) σ * σ ^ 2

theorem bound_reach (hA : 0 < A) (k : ℕ) (hc : 0 < C) :
    PowerBound A k (12 + 4*k) (reachScale C) := by
  have hk := bound_kappa A k hc
  have hs := (PowerBound.sigma hA k).pow 2
  exact ((hk.mul ((hk.mul hs).div (show (0:ℝ) < 100 by norm_num))).mul hs).cast (by ring)

theorem bound_beta (hA : 0 < A) (k : ℕ) (hc : 0 < C) :
    PowerBound A k (24 + 8*k) (beta C) :=
  ((((bound_reach hA k hc).div (show (0:ℝ) < 8 by norm_num)).pow 2).div
    (show (0:ℝ) < 2 by norm_num)).cast (by ring)

theorem bound_floorDeg (hA : 0 < A) (k : ℕ) (hc : 0 < C) :
    PowerBound A k (24 + 8*k) (floorDeg C) :=
  ((bound_side A k hc).weaken (show 7 ≤ 24 + 8*k by omega)).min
    ((bound_beta hA k hc).div (show (0:ℝ) < 1000 by norm_num))

theorem bound_width (hA : 0 < A) (k : ℕ) (hc : 0 < C) :
    PowerBound A k (24 + 8*k) (width C) :=
  (bound_floorDeg hA k hc).div (show 0 < 8 * C by positivity)

/-- A simultaneous lower bound for every density-dependent budget. -/
def capacity (C d σ : ℝ) :=
  min (d ^ 2)
    (min (reachScale C d σ / (64*C))
      (min (width C d σ)
        (min (floorDeg C d σ / 8) (floorDeg C d σ * width C d σ / 8))))

theorem bound_capacity (hA : 0 < A) (k : ℕ) (hc : 0 < C) :
    PowerBound A k (48 + 16*k) (capacity C) := by
  have hf := bound_floorDeg hA k hc
  have hw := bound_width hA k hc
  have h₈ : (0:ℝ) < 8 := by norm_num
  have hd := ((PowerBound.base A k).pow 2).weaken (show 1 * 2 ≤ 48 + 16*k by omega)
  have hr := ((bound_reach hA k hc).div (show 0 < 64*C by positivity)).weaken
    (show 12 + 4*k ≤ 48 + 16*k by omega)
  have hn : 24 + 8*k ≤ 48 + 16*k := by omega
  have he := (((hf.mul hw).div h₈).cast
    (show (24 + 8*k) + (24 + 8*k) = 48 + 16*k by ring))
  exact hd.min (hr.min ((hw.weaken hn).min (((hf.div h₈).weaken hn).min he)))

end ArrayChowla.Paths
end
end

-- Chowla.Paths.Choices
/-! # Scalar and central choices for the endpoint-size threshold -/

noncomputable section
noncomputable section
namespace ArrayChowla.Paths

variable {C d c J : ℝ}

/-- J = 0 gives the scalar threshold. In the central case J bounds the
number of sums of right horizontal constants for a pair of endpoints. -/
def testCut (C c d J : ℝ) := c * side C d ^ 4 / (1 + J)

theorem kappa_le_one (hc : 1 ≤ C) (hd : 0 < d) (hd1 : d ≤ 1) : kappa C d ≤ 1 := by
  have hc' := zero_lt_one.trans_le hc
  have h1 : d ^ 3 ≤ 1 := pow_le_one₀ hd.le hd1
  have h2 : d ^ 3 / C ≤ 1 := (div_le_one hc').mpr (h1.trans hc)
  have h3 := pow_le_one₀ (by positivity : 0 ≤ d ^ 3 / C) h2 (n := 2)
  refine (div_le_one (by positivity : 0 < 8 * (2 + 4 * C) ^ 2)).mpr (h3.trans ?_)
  have h4 := one_le_pow₀ (by linarith : 1 ≤ 2 + 4 * C) (n := 2)
  linarith

theorem side_le_one (hc : 1 ≤ C) (hd : 0 < d) (hd1 : d ≤ 1) : side C d ≤ 1 := by
  have h1 := mul_le_of_le_one_right hd.le (kappa_le_one hc hd hd1)
  unfold side
  linarith

theorem testCut_small (hc : 1 ≤ C) (hd : 0 < d) (hd1 : d ≤ 1)
    (hc₀ : 0 < c) (hsmall : 4 * C * c ≤ 1) (hj : 0 ≤ J) :
    0 < testCut C c d J ∧ C * testCut C c d J ≤ side C d / 2 / 2 := by
  have hc' := zero_lt_one.trans_le hc
  have hp := side_pos hc' hd
  have h1 : side C d ^ 4 ≤ side C d := by
    simpa only [pow_one] using pow_le_pow_of_le_one hp.le (side_le_one hc hd hd1)
      (show 1 ≤ 4 by decide)
  have h2 : testCut C c d J ≤ c * side C d :=
    (div_le_self (by positivity) (by linarith : 1 ≤ 1 + J)).trans
      (mul_le_mul_of_nonneg_left h1 hc₀.le)
  refine ⟨by unfold testCut; positivity,?_⟩
  linarith [mul_le_mul_of_nonneg_left h2 hc'.le, mul_le_mul_of_nonneg_right hsmall hp.le]

/-- One fixed power and one fixed constant work for both applications.
In particular no constant depends on the number of central lifting steps. -/
theorem testCut_range (hc : 0 < C) (hc₀ : 0 < c) :
    ∃ A : ℝ, 0 < A ∧ ∀ d J : ℝ, 0 < d → d ≤ 1 → 0 ≤ J → (1+J) * d ≤ 1 →
      Range A 29 d (testCut C c d J) := by
  obtain ⟨a,ha,h⟩ := bound_side 1 1 hc
  refine ⟨c * a ^ 4, by positivity,?_⟩
  intro d J hd hd1 hj hj'
  have h1 : a * d ^ 7 ≤ side C d :=
    h d d ⟨hd,hd1,by simp⟩
  have h2 := pow_le_pow_left₀ (by positivity : 0 ≤ a * d ^ 7) h1 4
  refine ⟨hd, hd1, ?_⟩
  rw [testCut, le_div_iff₀ (by positivity)]
  calc
    _ = c * (a * d ^ 7) ^ 4 * ((1+J)*d) := by ring
    _ ≤ c * (a * d ^ 7) ^ 4 := mul_le_of_le_one_right (by positivity) hj'
    _ ≤ _ := mul_le_mul_of_nonneg_left h2 hc₀.le

end ArrayChowla.Paths
end
end

-- Chowla.Paths.Scale
/-! # Uniform numerical choices for both applications of the path lemma -/

noncomputable section
noncomputable section
open Filter
namespace ArrayChowla.Paths

variable {A C N w d σ r ε B a γ : ℝ} {m k : ℕ}

/-- A fixed power gap absorbs every fixed constant. -/
theorem absorb {p q : ℝ} (hpq : p < q) (a : ℝ) :
    ∀ᶠ N : ℝ in atTop, a * N ^ p ≤ N ^ q := by
  filter_upwards [eventually_gt_atTop 0,
    (tendsto_rpow_atTop (sub_pos.mpr hpq)).eventually (eventually_ge_atTop a)] with N hN h
  change a ≤ N ^ (q-p) at h
  refine (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ N ^ p)).trans ?_
  rw [← Real.rpow_add hN, sub_add_cancel]

/-- Uniformity in d and σ, including parameters that depend on N. -/
theorem PowerBound.absorb {f : ℝ → ℝ → ℝ} (h : PowerBound A k m f)
    (hg : a * m < γ) :
    ∀ᶠ N : ℝ in atTop, ∀ d σ, Range A k d σ → N ^ (-a) ≤ 8*d → N ^ (-γ) ≤ f d σ := by
  obtain ⟨b,hb,hf⟩ := h
  have he : -γ < -a * (m:ℝ) := by linarith
  filter_upwards [eventually_gt_atTop 0,
    ArrayChowla.Paths.absorb he ((8:ℝ)^m / b)] with N hN h
  intro d σ hR hd
  rw [Real.rpow_mul_natCast hN.le] at h
  have hh := h.trans (pow_le_pow_left₀ (by positivity : 0 ≤ N ^ (-a)) hd m)
  rw [div_mul_eq_mul_div, div_le_iff₀ hb, mul_pow] at hh
  refine le_trans ?_ (hf _ _ hR)
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (8:ℝ) ^ m)
  linarith

theorem admissible_of_capacity (hc : 0 < C) (hA : 0 < A) (hR : Range A k d σ)
    (hr : 0 < r) (hε : 0 ≤ ε) (he : 2 * ε ≤ r ^ 2) (he' : 8 * C * ε ≤ r ^ 4)
    (hw : w ≤ B) (hb : r ^ 2 ≤ B) (hcap : B ≤ capacity C d σ) :
    Admissible w C ε d σ r B := by
  simp only [capacity, le_min_iff] at hcap
  obtain ⟨h1,h2,h3,h4,h5⟩ := hcap
  have hh : 0 < σ := (mul_pos hA (pow_pos hR.dpos k)).trans_le hR.sig
  have hd : d ^ 2 ≤ d := by nlinarith [hR.dle, hR.dpos]
  have h6 := (le_div_iff₀ (show 0 < 64 * C by positivity)).mp h2
  have h7 := (le_div_iff₀ (by norm_num : (0:ℝ) < 8)).mp h5
  have h8 := mul_le_mul_of_nonneg_left hb (show 0 ≤ 64 * C by positivity)
  refine ⟨hR.dpos, hh, hr, hb.trans h1, ?_, he, he', ?_, hw.trans h3, ?_, ?_, ?_⟩
  · linarith
  · unfold reachScale at h6
    linarith
  · linarith
  · linarith
  · linarith

/-- The spectral, per-stage and cumulative error scales. -/
def spectralError (N : ℝ) := N ^ (-(1:ℝ)/3)
def spectralCut (N : ℝ) := N ^ (-(1:ℝ)/24)
def stageLoss (N : ℝ) := N ^ (-(1:ℝ)/20000)
def totalLoss (N : ℝ) := N ^ (-(1:ℝ)/40000)

theorem eventually_admissible (hc : 0 < C) (hA : 0 < A) (k : ℕ)
    (ha : a * ((48 + 16*k : ℕ) : ℝ) < 1/40000) :
    ∀ᶠ N : ℝ in atTop, ∀ w d σ, w ≤ N⁻¹ → Range A k d σ → N ^ (-a) ≤ 8*d →
      Admissible w C (spectralError N) d σ (spectralCut N) (totalLoss N) := by
  have hcap := (bound_capacity hA k hc).absorb ha
  have h₁ := absorb (show -(1:ℝ)/3 < -(1:ℝ)/24 * (2:ℕ) by norm_num) 2
  have h₂ := absorb (show -(1:ℝ)/3 < -(1:ℝ)/24 * (4:ℕ) by norm_num) (8*C)
  filter_upwards [eventually_ge_atTop 1, hcap, h₁, h₂] with N hN hcap' h₁' h₂'
  intro w d σ hw hR hd
  have hp : 0 < N := zero_lt_one.trans_le hN
  rw [Real.rpow_mul_natCast hp.le] at h₁' h₂'
  have hw' : N⁻¹ ≤ totalLoss N := by
    unfold totalLoss
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hN (by norm_num)
  have hb : spectralCut N ^ 2 ≤ totalLoss N := by
    unfold spectralCut totalLoss
    rw [← Real.rpow_mul_natCast hp.le]
    exact Real.rpow_le_rpow_of_exponent_le hN (by norm_num)
  exact admissible_of_capacity hc hA hR (by unfold spectralCut; positivity)
    (by unfold spectralError; positivity) h₁' h₂' (hw.trans hw') hb (by simpa only [totalLoss, neg_div] using hcap' d σ hR hd)

/-- The number of lifts is the integer part of (log Y)^10. A power
400000 lower bound for the cardinality suffices. -/
theorem lift_count {Y : ℝ} (hN : 0 < N) (hY : 0 ≤ Real.log Y)
    (hl : Real.log Y ^ 400000 ≤ N) :
    (⌊Real.log Y ^ 10⌋₊ : ℝ) * stageLoss N ≤ totalLoss N := by
  have hh : Real.log Y ^ 10 ≤ N ^ ((1:ℝ)/40000) := by
    have hf := Real.rpow_le_rpow (pow_nonneg hY 400000) hl (show (0:ℝ) ≤ 1/40000 by norm_num)
    rw [← Real.rpow_natCast_mul hY, show ((400000:ℕ):ℝ) * (1/40000) = (10:ℕ) by norm_num,
      Real.rpow_natCast] at hf
    exact hf
  have h := (Nat.floor_le (pow_nonneg hY 10)).trans hh
  unfold stageLoss totalLoss
  refine (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ N ^ (-(1:ℝ)/20000))).trans ?_
  rw [← Real.rpow_add hN, show (1:ℝ)/40000 + -1/20000 = -1/40000 by norm_num]

end ArrayChowla.Paths
end
end

-- Chowla.Paths.PrimeBudget
/-! # The logarithmic iteration budget for dyadic primes -/

noncomputable section
noncomputable section
open Finset Filter
namespace ArrayChowla.Paths

open ArrayChowla.PrimeTwist ErdosGRH

variable {N Y Q a A C : ℝ}

/-- Even rounding the number of lifts upwards fits the cumulative budget. -/
theorem lift_count_ceil (hN : 0 < N) (hY : 2 ≤ Real.log Y)
    (hl : Real.log Y ^ 440000 ≤ N) :
    (⌈Real.log Y ^ 10⌉₊ : ℝ) * stageLoss N ≤ totalLoss N := by
  have hy : 1 ≤ Real.log Y := by linarith
  have hh : Real.log Y ^ 11 ≤ N ^ ((1:ℝ)/40000) := by
    have hf := Real.rpow_le_rpow (pow_nonneg (zero_le_one.trans hy) 440000) hl
      (show (0:ℝ) ≤ 1/40000 by norm_num)
    rw [← Real.rpow_natCast_mul (zero_le_one.trans hy),
      show ((440000:ℕ):ℝ) * (1/40000) = (11:ℕ) by norm_num,
      Real.rpow_natCast] at hf
    exact hf
  have hc : (⌈Real.log Y ^ 10⌉₊ : ℝ) ≤ Real.log Y ^ 11 := by
    refine (Nat.ceil_lt_add_one (pow_nonneg (zero_le_one.trans hy) 10)).le.trans ?_
    rw [pow_succ _ 10]
    have h₁ := one_le_pow₀ hy (n := 10)
    linarith [mul_le_mul_of_nonneg_left hY (zero_le_one.trans h₁)]
  unfold stageLoss totalLoss
  refine (mul_le_mul_of_nonneg_right (hc.trans hh) (by positivity : 0 ≤ N ^ (-(1:ℝ)/20000))).trans ?_
  rw [← Real.rpow_add hN, show (1:ℝ)/40000 + -1/20000 = -1/40000 by norm_num]

theorem scale_card_lower (hy : 8 ≤ Real.log Y)
    (hq : Real.log Y ^ 1000000 ≤ Q) (hup : Q ≤ Y)
    (hcount : Q / Real.log Q ≤ 8 * N) : Real.log Y ^ 440000 ≤ N := by
  have h1 : 1 ≤ Real.log Y := by linarith
  have h0 := zero_le_one.trans h1
  have hqy : Real.log Y ≤ Q := by
    exact (show Real.log Y ≤ Real.log Y ^ 1000000 by
      simpa only [pow_one] using pow_le_pow_right₀ h1 (show 1 ≤ 1000000 by decide)).trans hq
  have hq1 : 1 < Q := by linarith
  have hlog := Real.log_le_log (zero_lt_one.trans hq1) hup
  have h2 : 8 * Real.log Y ^ 440000 * Real.log Q ≤ Q := by
    calc
      _ ≤ Real.log Y * Real.log Y ^ 440000 * Real.log Y := by
        exact mul_le_mul (mul_le_mul_of_nonneg_right hy (pow_nonneg h0 _)) hlog
          (Real.log_pos hq1).le (mul_nonneg h0 (pow_nonneg h0 _))
      _ = Real.log Y ^ 440002 := by
        rw [pow_succ _ 440001, pow_succ _ 440000, mul_comm (Real.log Y)]
      _ ≤ _ := (pow_le_pow_right₀ h1 (show 440002 ≤ 1000000 by decide)).trans hq
  have h3 := (le_div_iff₀ (Real.log_pos hq1)).mpr h2
  exact le_of_mul_le_mul_left (h3.trans hcount) (by norm_num)

theorem dyadic_upper (hq : 2 ≤ Q) (hy : Q ^ 3 ≤ Y) :
    ((dyadicPrimes Q).card : ℝ) ≤ Y := by
  have hp : 0 < Q := by linarith
  have hcard : (dyadicPrimes Q).card ≤ ⌈2*Q⌉₊ := by
    refine (card_filter_le _ _).trans ?_
    rw [Nat.card_Ico]
    exact Nat.sub_le _ _
  refine (Nat.cast_le.mpr hcard).trans ((Nat.ceil_lt_add_one (by positivity)).le.trans ?_)
  have hh : 4 ≤ Q ^ 2 := by nlinarith
  linarith [mul_le_mul_of_nonneg_left hh hp.le]

/-- Uniform in Q and in both the scalar and central choices of σ. -/
theorem eventually_dyadic_budget (hGRH : DirichletLNonvanishingRightOfHalf)
    (hc : 0 < C) (hA : 0 < A) (k : ℕ)
    (ha : a * ((48 + 16*k : ℕ) : ℝ) < 1/40000) :
    ∀ᶠ Y : ℝ in atTop, ∀ Q, Real.log Y ^ 1000000 ≤ Q → Q ^ 3 ≤ Y →
    let N : ℝ := (dyadicPrimes Q).card
    0 < N ∧ N ≤ Y ∧ (⌈Real.log Y ^ 10⌉₊ : ℝ) * stageLoss N ≤ totalLoss N ∧
      ∀ d σ, Range A k d σ → N ^ (-a) ≤ 8*d →
        Admissible (1 / Y) C (spectralError N) d σ (spectralCut N) (totalLoss N) := by
  obtain ⟨Q₀,hQ₀⟩ := eventually_atTop.mp (eventually_dyadic_lower hGRH)
  obtain ⟨N₀,hN₀⟩ := eventually_atTop.mp (eventually_admissible hc hA k ha)
  filter_upwards [Real.tendsto_log_atTop.eventually (eventually_ge_atTop 8),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop Q₀),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop N₀)] with Y hy hq hn
  intro Q hQ hub
  let N : ℝ := (dyadicPrimes Q).card
  have h1 : 1 ≤ Real.log Y := by linarith
  have hpow (i : ℕ) (hi : 1 ≤ i) : Real.log Y ≤ Real.log Y ^ i := by
    simpa only [pow_one] using pow_le_pow_right₀ h1 hi
  have hl : Real.log Y ≤ Q := (hpow _ (by decide)).trans hQ
  have hq2 : 2 ≤ Q := by linarith
  have hqy : Q ≤ Y := by
    have hq1 : 1 ≤ Q := by linarith
    exact (show Q ≤ Q ^ 3 by
      simpa only [pow_one] using pow_le_pow_right₀ hq1 (show 1 ≤ 3 by decide)).trans hub
  have hL : Real.log Y ^ 440000 ≤ N :=
    scale_card_lower hy hQ hqy (hQ₀ Q (hq.trans hl))
  have hN' : Real.log Y ≤ N := (hpow _ (by decide)).trans hL
  have hN : 0 < N := by linarith
  have hNY : N ≤ Y := dyadic_upper hq2 hub
  refine ⟨hN,hNY,lift_count_ceil hN (by linarith) hL,?_⟩
  intro d σ hR hd
  apply hN₀ N (hn.trans hN') _ _ _ _ hR hd
  rw [← one_div]
  exact one_div_le_one_div_of_le hN hNY

end ArrayChowla.Paths
end
end

-- Chowla.Paths.Stage
/-! # Quantitative choices for one lift

The same estimates apply for the scalar cutoff and for the smaller
central cutoff. All constants below are independent of the input graph.
-/

noncomputable section
noncomputable section
open Filter
namespace ArrayChowla.Paths

variable {A C c d J N σ a t b α θ w e D : ℝ}

structure StageParams (N t D σ α θ w e : ℝ) : Prop where
  small : 24 * σ ≤ t ^ 3
  large : 8 ≤ t ^ 3 * N
  start : w ≤ σ
  strong : w ≤ θ
  fraction : θ ≤ 1
  major : spectralError N ≤ e
  loss : (2 + 20 * (2/D) ^ 6) * e ≤ stageLoss N

/-- The first two entries pay for the initial and strong cluster thresholds.
The third pays for the propagation over six weak steps. -/
def stageCapacity (C d σ : ℝ) :=
  let t := side C d / 2
  let D := floorDeg C d σ / 2
  let α := t ^ 3 / 4
  min σ (min (α * (beta C d σ / 2) / 3000) (α * D ^ 6 / 1000000))

theorem bound_stageCapacity (hA : 0 < A) (hC : 0 < C) :
    PowerBound A 29 1557 (stageCapacity C) := by
  have h2 : (0:ℝ) < 2 := by norm_num
  have hα := (((bound_side A 29 hC).div h2).pow 3).div (show (0:ℝ) < 4 by norm_num)
  have hb := (bound_beta hA 29 hC).div h2
  have hD := (bound_floorDeg hA 29 hC).div h2
  have hθ := (hα.mul hb).div (show (0:ℝ) < 3000 by norm_num)
  have hlast := (hα.mul (hD.pow 6)).div (show (0:ℝ) < 1000000 by norm_num)
  exact ((PowerBound.sigma hA 29).weaken (by decide : 29 ≤ 1557)).min
    ((hθ.weaken (by decide)).min hlast)

theorem stage_loss_bound (hN : 1 ≤ N) (hd : 0 < D) (hd1 : D ≤ 1) (hp : 0 < α)
    (hcap : stageLoss N ≤ α * D ^ 6 / 1000000) :
    (2 + 20 * (2 / D) ^ 6) * (600 * N ^ (-(1:ℝ)/10000) / α) ≤ stageLoss N := by
  have hN' := zero_lt_one.trans_le hN
  have hs : 0 < stageLoss N := by unfold stageLoss; positivity
  have hw : N ^ (-(1:ℝ)/10000) = stageLoss N * stageLoss N := by
    unfold stageLoss
    rw [← Real.rpow_add hN']
    norm_num
  rw [hw]
  have h1 : (2 * D ^ 6 + 20 * 2 ^ 6) * 600 ≤ 1000000 := by
    linarith [pow_le_one₀ hd.le hd1 (n := 6)]
  have h2 : (2 * D ^ 6 + 20 * 2 ^ 6) * 600 * stageLoss N ≤ α * D ^ 6 := by
    linarith [mul_le_mul_of_nonneg_right h1 hs.le]
  field_simp
  linarith [mul_le_mul_of_nonneg_right h2 hs.le]

theorem beta_le_one (hc : 1 ≤ C) (hd : 0 < d) (hd1 : d ≤ 1)
    (hs : 0 ≤ σ) (hs1 : σ ≤ 1) : beta C d σ ≤ 1 := by
  have hk := kappa_pos (zero_lt_one.trans_le hc) hd
  have hk1 := kappa_le_one hc hd hd1
  have hsq := pow_le_one₀ hs hs1 (n := 2)
  have hp := (mul_le_of_le_one_right hk.le hsq).trans hk1
  have h1 : pairThreshold (kappa C d) σ ≤ 1 := by unfold pairThreshold; linarith
  have h2 : 0 ≤ pairThreshold (kappa C d) σ := by unfold pairThreshold; positivity
  have h3 := (mul_le_of_le_one_right (mul_nonneg hk.le h2) hsq).trans
    ((mul_le_of_le_one_right hk.le h1).trans hk1)
  have h4 : kappa C d * pairThreshold (kappa C d) σ * σ ^ 2 / 8 ≤ 1 := by linarith
  unfold beta pathThreshold
  linarith [pow_le_one₀ (by positivity) h4 (n := 2)]

theorem stage_small (hc : 1 ≤ C) (hpos : 0 < c) (hc₁ : 192*c ≤ 1)
    (hd : 0 < d) (hd1 : d ≤ 1) (hj : 0 ≤ J) :
    24 * testCut C c d J ≤ (side C d / 2) ^ 3 := by
  have hs := side_pos (zero_lt_one.trans_le hc) hd
  have h1 : side C d ^ 4 ≤ side C d ^ 3 :=
    pow_le_pow_of_le_one hs.le (side_le_one hc hd hd1) (by decide)
  have h2 : testCut C c d J ≤ c * side C d ^ 3 :=
    (div_le_self (by positivity) (by linarith : 1 ≤ 1 + J)).trans
      (mul_le_mul_of_nonneg_left h1 hpos.le)
  linarith [mul_le_mul_of_nonneg_right hc₁ (pow_nonneg hs.le 3)]

theorem stage_of_capacity (hN : 1 ≤ N) (hc : 1 ≤ C) (hd : 0 < d) (hd1 : d ≤ 1)
    (hsmall : 24 * σ ≤ (side C d / 2) ^ 3) (hcap : stageLoss N ≤ stageCapacity C d σ) :
    let t := side C d / 2
    let D := floorDeg C d σ / 2
    let α := t ^ 3 / 4
    let θ := α * (beta C d σ / 2) / 3000
    let w := N ^ (-(1:ℝ)/10000)
    StageParams N t D σ α θ w (600 * w / α) := by
  let t := side C d / 2
  let D := floorDeg C d σ / 2
  let α := t ^ 3 / 4
  let θ := α * (beta C d σ / 2) / 3000
  let w := N ^ (-(1:ℝ)/10000)
  have hN' := zero_lt_one.trans_le hN
  have hC := zero_lt_one.trans_le hc
  have hT : 0 < t := half_pos (side_pos hC hd)
  have ht1 : t ≤ 1 := by unfold t; linarith [side_le_one hc hd hd1]
  have ht3 := pow_le_one₀ hT.le ht1 (n := 3)
  have hα : 0 < α := by unfold α; positivity
  have hα1 : α ≤ 1 := by unfold α; linarith
  have hw : 0 < w := by unfold w; positivity
  have hw₁ : w ≤ stageLoss N :=
    Real.rpow_le_rpow_of_exponent_le hN (by norm_num)
  have hw₂ : N⁻¹ ≤ w := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hN (by norm_num)
  simp only [stageCapacity, le_min_iff] at hcap
  obtain ⟨ha,hb,hc'⟩ := hcap
  have hs : 0 < σ := hw.trans_le (hw₁.trans ha)
  change 24 * σ ≤ t ^ 3 at hsmall
  have hs1 : σ ≤ 1 := by linarith
  have hβ := beta_le_one hc hd hd1 hs.le hs1
  have hθ : θ ≤ α / 3000 := by
    unfold θ
    linarith [mul_le_of_le_one_right hα.le (by linarith : beta C d σ / 2 ≤ 1)]
  have hD : 0 < D := half_pos (floorDeg_pos hC hd hs)
  have hD1 : D ≤ 1 := by
    have hle : floorDeg C d σ ≤ side C d := min_le_left _ _
    unfold D
    linarith [side_le_one hc hd hd1]
  refine ⟨hsmall,?_,hw₁.trans ha,hw₁.trans hb,?_,?_,stage_loss_bound hN hD hD1 hα hc'⟩
  · have h₁ := hw₂.trans ((hw₁.trans hb).trans hθ)
    rw [← one_div, div_le_iff₀ hN'] at h₁
    change 8 ≤ t ^ 3 * N
    unfold α at h₁
    linarith
  · change θ ≤ 1
    linarith
  · have h₁ : spectralError N ≤ w :=
      Real.rpow_le_rpow_of_exponent_le hN (by norm_num)
    refine h₁.trans ((le_div_iff₀ hα).mpr ?_)
    change w * α ≤ 600 * w
    linarith [mul_le_of_le_one_right hw.le hα1]

/-- Quantitative geometric stage for either endpoint-size threshold. -/
theorem eventually_stage (hc : 1 ≤ C) (hp : 0 < c) (hc₁ : 192*c ≤ 1)
    (ha : a * 1557 < 1/20000) :
    ∀ᶠ N : ℝ in atTop, ∀ d J, 0 < d → d ≤ 1 → 0 ≤ J → (1+J)*d ≤ 1 → N ^ (-a) ≤ 8*d →
      let σ := testCut C c d J
      let t := side C d / 2
      let D := floorDeg C d σ / 2
      let α := t ^ 3 / 4
      let θ := α * (beta C d σ / 2) / 3000
      let w := N ^ (-(1:ℝ)/10000)
      StageParams N t D σ α θ w (600*w/α) := by
  have hC := zero_lt_one.trans_le hc
  obtain ⟨A,hA,h⟩ := testCut_range hC hp
  have ha' : a * ((1557:ℕ):ℝ) < 1/20000 := by norm_num; exact ha
  filter_upwards [eventually_ge_atTop 1,(bound_stageCapacity hA hC).absorb ha'] with N hN hcap
  intro d J hd hd1 hj hj' hdens
  exact stage_of_capacity hN hc hd hd1 (stage_small hc hp hc₁ hd hd1 hj)
    (by simpa only [stageLoss, neg_div] using hcap d _ (h d J hd hd1 hj hj') hdens)

end ArrayChowla.Paths
end
end

-- Chowla.Paths.Cross
/-! # A rectangular upper bound from the quadratic error estimate -/

noncomputable section
noncomputable section
open Finset
namespace ArrayChowla.Paths

variable {α : Type*} [Fintype α] {w ε C : ℝ} {E T : α → α → ℝ}

theorem form_add (E : α → α → ℝ) (f g : α → ℝ) (w : ℝ) :
    form w E univ univ (fun x => f x + g x) (fun x => f x + g x) =
      form w E univ univ f f + form w E univ univ f g +
        (form w E univ univ g f + form w E univ univ g g) := by
  simp only [form, add_mul, mul_add, avg_add]
  ring

theorem form_diff (E : α → α → ℝ) (f g : α → ℝ) (w : ℝ) :
    form w E univ univ (fun x => f x - g x) (fun x => f x - g x) =
      form w E univ univ f f - form w E univ univ f g -
        (form w E univ univ g f - form w E univ univ g g) := by
  simp only [form, sub_mul, mul_sub, avg_sub]
  ring

theorem dot_parallelogram (f g : α → ℝ) (w : ℝ) :
    dot w univ (fun x => f x + g x) (fun x => f x + g x) +
      dot w univ (fun x => f x - g x) (fun x => f x - g x) =
      2 * (dot w univ f f + dot w univ g g) := by
  simp only [dot, add_mul, mul_add, sub_mul, mul_sub, avg_add, avg_sub]
  ring

/-- Polarization without a symmetry assumption on the error kernel. -/
theorem SmallForm.cross (he : SmallForm w ε E) (f g : α → ℝ) :
    form w E univ univ f g + form w E univ univ g f ≤
      ε * (dot w univ f f + dot w univ g g) := by
  have h1 := (abs_le.mp (he (fun x => f x + g x))).2
  have h2 := (abs_le.mp (he (fun x => f x - g x))).1
  rw [form_add] at h1
  rw [form_diff] at h2
  have h3 := congrArg (ε * ·) (dot_parallelogram f g w)
  linarith

theorem Majorant.rect (h : Majorant w C ε T) (ht : Bounds w T) (s t : Finset α) :
    edges w T s t ≤ C * mass w s * mass w t + ε * (mass w s + mass w t) / 2 := by
  classical
  obtain ⟨E,he,hs⟩ := h.error
  have hr := hs.cross (ind s) (ind t)
  rw [form_ind, form_ind, dot_ind, dot_ind] at hr
  have hb (a b : Finset α) :
      edges w T a b ≤ mass w a * (mass w b * C) + edges w E a b := by
    have hle : edges w T a b ≤ total w (fun x y => C + E x y) a b :=
      edges_le ht.hw fun _ _ _ _ => he _ _
    rw [total_add w a b (fun _ _ => C) E, total_const] at hle
    exact hle
  linarith [hb s t, hb t s, edges_swap ht.symm w s t]

end ArrayChowla.Paths
end
end

-- Chowla.Paths.Unreached
/-! # Counting vertices left outside the strong and weak walks -/

noncomputable section
noncomputable section
open Finset
open scoped Classical
namespace ArrayChowla.Paths

variable {α : Type*}
  {S A B : Finset α} {Ts Tw T : α → α → ℝ} {n : ℕ} {x y : α}

/-- Four strong steps followed by at most n weak steps. -/
def Arrives (Ts Tw : α → α → ℝ) (S : Finset α) (n : ℕ) (x : α) : Prop :=
  ∃ y, Reaches Ts S 4 y ∧ Reaches Tw {y} n x

def missing (Ts Tw : α → α → ℝ) (S : Finset α) (n : ℕ) (A : Finset α) : Finset α :=
  A.filter fun x => ¬ Arrives Ts Tw S n x

theorem mem_missing :
    x ∈ missing Ts Tw S n A ↔ x ∈ A ∧ ¬ Arrives Ts Tw S n x := mem_filter

theorem missing_subset (Ts Tw : α → α → ℝ) (S : Finset α) (n : ℕ) (A : Finset α) :
    missing Ts Tw S n A ⊆ A := filter_subset _ _

theorem Arrives.more (h : Arrives Ts Tw S n x) : Arrives Ts Tw S (n+1) x := by
  obtain ⟨z,hz,hx⟩ := h
  exact ⟨z,hz,hx.more⟩

theorem Arrives.step (h : Arrives Ts Tw S n x) (he : 0 < Tw x y) :
    Arrives Ts Tw S (n+1) y := by
  obtain ⟨z,hz,hx⟩ := h
  exact ⟨z,hz,hx.step he⟩

theorem Arrives.strong (Tw : α → α → ℝ) (h : Reaches Ts S 4 x) :
    Arrives Ts Tw S 0 x :=
  ⟨x,h,Reaches.start _ (mem_singleton_self _)⟩

variable [Fintype α] {w e t σ β : ℝ}

/-- The strong phase of propagation. -/
theorem missing_strong (h : Bounds w T) (hs : Bounds w Ts) (hle : ∀ x y, Ts x y ≤ T x y)
    (hp : PathBound w T A σ β)
    (hloss : edges w T univ univ - edges w Ts univ univ < β / 4)
    (hS : S ⊆ A) (hSm : σ ≤ mass w S) (Tw : α → α → ℝ) :
    mass w (missing Ts Tw S 0 A) < σ := by
  by_contra! hm
  let R := missing Ts Tw S 0 A
  have hq : 0 < quad w Ts S R := by
    linarith [hp S hS R (missing_subset _ _ _ _ _) hSm hm, quad_loss h hs hle S R]
  obtain ⟨a,ha,b,c,d,x,hx,hab,hbc,hcd,hdx⟩ := exists_path hs hq
  exact (mem_missing.mp hx).2
    (Arrives.strong Tw (((((Reaches.start Ts ha).step hab).step hbc).step hcd).step hdx))

theorem no_edges_arrived (hw : Bounds w Tw) (hx : x ∈ missing Ts Tw S (n+1) B)
    (A : Finset α) : deg w Tw x A = deg w Tw x (missing Ts Tw S n A) := by
  unfold deg missing
  rw [avg_filter]
  apply avg_congr
  intro y _
  split
  · rfl
  · rename_i h
    have ha := Classical.byContradiction h
    refine le_antisymm (le_of_not_gt ?_) (hw.nonneg _ _)
    intro he
    exact (mem_missing.mp hx).2 (ha.step (he.trans_eq (hw.symm x y)))

/-- At the next step every unavailable edge either has already been
deleted, or points to a vertex missed at the previous step. -/
theorem missing_edges (h : Bounds w T) (hw : Bounds w Tw) (hle : ∀ x y, Tw x y ≤ T x y)
    (hloss : edges w T univ univ - edges w Tw univ univ ≤ e)
    (hd : ∀ x ∈ B, t ≤ deg w T x A) (Ts : α → α → ℝ) (S : Finset α) (n : ℕ) :
    t * mass w (missing Ts Tw S (n+1) B) ≤
      e + edges w T (missing Ts Tw S (n+1) B) (missing Ts Tw S n A) := by
  let R := missing Ts Tw S (n+1) B
  let P := missing Ts Tw S n A
  have h1 (x : α) (hx : x ∈ R) :
      t ≤ (deg w T x univ - deg w Tw x univ) + deg w T x P := by
    have hd' := hd x (mem_missing.mp hx).1
    have hh : deg w Tw x P ≤ deg w T x P := avg_le h.hw fun y _ => hle x y
    have he : deg w Tw x A = deg w Tw x P := no_edges_arrived hw hx A
    linarith [deg_loss h.hw hle x A]
  have h2 := avg_le h.hw (s := R) (f := fun _ => t)
    (g := fun x => (deg w T x univ - deg w Tw x univ) + deg w T x P) h1
  rw [avg_const, avg_add, mul_comm] at h2
  refine h2.trans (add_le_add ?_ le_rfl)
  refine le_trans (avg_mono h.hw (subset_univ R) (fun x _ =>
    sub_nonneg.mpr (show deg w Tw x univ ≤ deg w T x univ from avg_le h.hw fun y _ => hle x y))) ?_
  rw [avg_sub]
  exact hloss

variable [DecidableEq α]

theorem missing_new (h : Bounds w T) (hw : Bounds w Tw) (hle : ∀ x y, Tw x y ≤ T x y)
    (hloss : edges w T univ univ - edges w Tw univ univ ≤ e)
    (hd : ∀ x ∈ B \ A, t ≤ deg w T x A) (Ts : α → α → ℝ) (S : Finset α) (n : ℕ) :
    t * mass w (missing Ts Tw S (n+1) (B \ A)) ≤ e + mass w (missing Ts Tw S n A) := by
  refine (missing_edges h hw hle hloss hd Ts S n).trans (add_le_add le_rfl ?_)
  rw [edges_swap h.symm]
  exact h.edges_mass _ _

omit [Fintype α] in
theorem missing_union (hw : 0 ≤ w) (Ts Tw : α → α → ℝ) (S A B : Finset α) (n : ℕ) :
    mass w (missing Ts Tw S (n+1) B) ≤
      mass w (missing Ts Tw S n A) + mass w (missing Ts Tw S (n+1) (B \ A)) := by
  have hs : missing Ts Tw S (n+1) B ⊆
      missing Ts Tw S n A ∪ missing Ts Tw S (n+1) (B \ A) := by
    intro x hx
    obtain ⟨hb, hn⟩ := mem_missing.mp hx
    by_cases ha : x ∈ A
    · exact mem_union.mpr (.inl (mem_missing.mpr ⟨ha,fun h => hn h.more⟩))
    · exact mem_union.mpr (.inr (mem_missing.mpr ⟨mem_sdiff.mpr ⟨hb,ha⟩,hn⟩))
  refine (mass_mono hw hs).trans ?_
  unfold mass
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast card_union_le _ _) hw

theorem missing_step (h : Bounds w T) (hw : Bounds w Tw) (hle : ∀ x y, Tw x y ≤ T x y)
    (hloss : edges w T univ univ - edges w Tw univ univ ≤ e) (he : 0 ≤ e)
    (ht : 0 < t) (ht' : t ≤ 1) (hd : ∀ x ∈ B \ A, t ≤ deg w T x A)
    (Ts : α → α → ℝ) (S : Finset α) (n : ℕ) :
    e + mass w (missing Ts Tw S (n+1) B) ≤ (e + mass w (missing Ts Tw S n A)) * (2 / t) := by
  rw [← mul_div_assoc, le_div_iff₀ ht]
  have h1 := mul_le_mul_of_nonneg_left (missing_union h.hw Ts Tw S A B n) ht.le
  have h2 := mul_le_of_le_one_right (add_nonneg he
    (mass_nonneg h.hw (missing Ts Tw S n A))) ht'
  linarith [missing_new h hw hle hloss hd Ts S n]

end ArrayChowla.Paths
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
namespace ArrayChowla.Paths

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

end ArrayChowla.Paths
end
end
