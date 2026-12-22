import Mathlib
import Conjectures.Erdos.P436.Lattice
import Conjectures.Goldbach.ChowlaLiouvilleAllOrders.C018PrimeTwist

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

-- Chowla.Freeze.Progression
/-! # Retention of complex correlation along a short progression

The residue classes modulo the fixed step are split into comparable
subprogressions. The last fragment is merged in each residue class.
-/

noncomputable section

noncomputable section
open Finset OAI.Erdos3
open scoped BigOperators

namespace Chowla.Freeze

variable {N m L : ℕ} {f g : ℕ → ℂ} {δ ε : ℝ}

private theorem sum_partition {α : Type} [AddCommMonoid α]
    (P : FiniteProgressionPartition N) (u : ℕ → α) :
    ∑ j ∈ range N, u j =
      ∑ i : P.Label, ∑ j ∈ range (P.length i), u (P.start i + P.step i * j) := by
  rw [← Fin.sum_univ_eq_sum_range, ← Equiv.sum_comp P.equiv, Fintype.sum_sigma]
  apply sum_congr rfl
  intro i _
  rw [← Fin.sum_univ_eq_sum_range (fun j => u (P.start i + P.step i * j))]
  simp only [P.equiv_val]

private theorem norm_card (f : ℕ → ℂ) (n : ℕ) :
    ‖∑ i ∈ range n, f i‖ = (n:ℝ) * ‖𝔼 i ∈ range n, f i‖ := by
  rw [← card_mul_expect, norm_mul, card_range, Complex.norm_natCast]

theorem progression (hm : 0 < m) (hL : 0 < L) (hfit : m*L ≤ N)
    (hf : δ ≤ ‖𝔼 j ∈ range N, f j‖) :
    ∃ a n : ℕ, L ≤ n ∧ n < 2*L ∧ a + m*(n-1) < N ∧
      δ ≤ ‖𝔼 j ∈ range n, f (a + m*j)‖ := by
  obtain ⟨P,hstep,hlen⟩ :=
    FiniteProgressionPartition.exists_comparable_residue_partition N m L hm hL hfit
  have hN := (Nat.mul_pos hm hL).trans_le hfit
  have he : ∑ i : P.Label, (P.length i:ℝ) = N := by
    simpa only [sum_const,card_range,nsmul_eq_mul,mul_one] using
      (sum_partition P (fun _ => (1:ℝ))).symm
  have : Nonempty P.Label := ⟨(P.equiv.symm ⟨0,hN⟩).1⟩
  by_contra! hno
  have hlt : ‖∑ j ∈ range N, f j‖ < (N:ℝ)*δ := by
    rw [sum_partition P f, ← he,sum_mul]
    refine (norm_sum_le _ _).trans_lt (sum_lt_sum_of_nonempty univ_nonempty (fun i _ => ?_))
    have hpos := hL.trans_le (hlen i).1
    have hpt := P.point_lt i (show P.length i-1 < P.length i by omega)
    rw [hstep i] at hpt ⊢
    rw [norm_card (fun j => f (P.start i + m*j))]
    exact mul_lt_mul_of_pos_left (hno (P.start i) (P.length i) (hlen i).1 (hlen i).2 hpt)
      (Nat.cast_pos.mpr hpos)
  rw [norm_card] at hlt
  exact (not_lt.mpr (mul_le_mul_of_nonneg_left hf (Nat.cast_nonneg N))) hlt

theorem retain (hN : 0 < N) (hf : δ ≤ ‖𝔼 j ∈ range N, f j‖)
    (hg : ∀ j < N, ‖f j - g j‖ ≤ ε) :
    δ - ε ≤ ‖𝔼 j ∈ range N, g j‖ := by
  have he : ‖𝔼 j ∈ range N, f j‖ - ‖𝔼 j ∈ range N, g j‖ ≤ ε := by
    refine (norm_sub_norm_le _ _).trans ?_
    rw [← expect_sub_distrib]
    exact (RCLike.norm_expect_le (K := ℂ)).trans
      (expect_le ⟨0,mem_range.mpr hN⟩ (fun i hi => hg _ (mem_range.mp hi)))
  linarith only [hf, he]

end Chowla.Freeze
end
end

-- Chowla.Freeze.Cell
/-! # Freezing a slowly varying approximation on one residue class -/

noncomputable section

noncomputable section
open Finset
open scoped BigOperators

namespace Chowla.Freeze
variable {N m a n : ℕ} {H R V : ℝ} {f g : ℕ → ℂ}

structure Cell (N m : ℕ) (H R V : ℝ) (f : ℕ → ℂ) (a n : ℕ) : Prop where
  pos : 0 < n
  long : H / V ≤ n
  last : a + m*(n-1) < N
  width : ∀ j < n, (m:ℝ)*j ≤ N * (1/(2*R^2))
  signal : R⁻¹ ≤ ‖𝔼 j ∈ range n, f (a + m*j)‖

lemma Cell.lt (h : Cell N m H R V f a n) {j : ℕ} (hj : j < n) :
    a + m*j < N :=
  (Nat.add_le_add_left (Nat.mul_le_mul_left m (show j ≤ n-1 by omega)) a).trans_lt h.last

lemma Cell.start (h : Cell N m H R V f a n) : a < N :=
  (Nat.le_add_right _ _).trans_lt h.last

lemma Cell.distance (h : Cell N m H R V f a n) {j : ℕ} (hj : j < n) :
    |((a+m*j:ℕ):ℝ)-a| ≤ N * (1/(2*R^2)) := by
  rw [Nat.cast_add, Nat.cast_mul, add_sub_cancel_left, abs_of_nonneg (by positivity)]
  exact h.width j hj

lemma Cell.retain (h : Cell N m H R V f a n) (hR : 1 ≤ R) (hV : 2*R ≤ V)
    (hfg : ∀ j < n, ‖f (a + m*j) - g j‖ ≤ R * (1/(2*R^2))) :
    V⁻¹ ≤ ‖𝔼 j ∈ range n, g j‖ := by
  have hr := zero_lt_one.trans_le hR
  refine le_trans ?_ (Freeze.retain h.pos h.signal hfg)
  rw [← one_div V]
  refine (one_div_le_one_div_of_le (by positivity) hV).trans_eq ?_
  field_simp
  ring

lemma big (hR : 1 ≤ R) (hV : 8*R^4 ≤ V) : 2*R ≤ V := by
  have hr : R ≤ R^4 := le_self_pow₀ hR (by decide)
  linarith

theorem exists_cell (hm : 0 < m) (hmb : (m:ℝ) ≤ R) (hR : 1 ≤ R)
    (hV : 8*R^4 ≤ V) (hH : V ≤ H) (hN : H ≤ N*R)
    (hf : R⁻¹ ≤ ‖𝔼 j ∈ range N, f j‖) :
    ∃ a n : ℕ, Cell N m H R V f a n := by
  have hr := zero_lt_one.trans_le hR
  have hv := lt_of_lt_of_le (by positivity : 0 < 8*R^4) hV
  have hh := hv.trans_le hH
  let L := ⌈H / V⌉₊
  have hL : 0 < L := Nat.ceil_pos.mpr (by positivity)
  have hL' : (L:ℝ) ≤ 2*(H / V) := by
    have h1 := (one_le_div hv).mpr hH
    have h2 : (L:ℝ) < H / V + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith only [h1,h2]
  have hw : (m:ℝ) * (2*L) ≤ N * (1/(2*R^2)) := by
    calc
      _ ≤ R * (2*(2*(H/V))) :=
        mul_le_mul hmb (mul_le_mul_of_nonneg_left hL' (by norm_num)) (by positivity) hr.le
      _ ≤ R * (2*(2*((N*R)/(8*R^4)))) := by
        gcongr
      _ = _ := by field_simp; ring
  have hfit : m*L ≤ N := by
    have h1 : 1/(2*R^2) ≤ 1 := (div_le_one (by positivity)).mpr
      (by nlinarith [one_le_pow₀ hR (n := 2)])
    have h2 := hw.trans (mul_le_of_le_one_right (Nat.cast_nonneg N) h1)
    exact_mod_cast (show (m:ℝ)*L ≤ N from (mul_le_mul_of_nonneg_left
      (show (L:ℝ) ≤ 2*L by linarith [Nat.cast_nonneg (α := ℝ) L]) (by positivity)).trans h2)
  obtain ⟨a,n,hn,hn',hl,hs⟩ := progression hm hL hfit hf
  refine ⟨a,n,hL.trans_le hn,(Nat.le_ceil _).trans (Nat.cast_le.mpr hn),hl,?_,hs⟩
  intro j hj
  exact (mul_le_mul_of_nonneg_left (show (j:ℝ) ≤ 2*L by exact_mod_cast (hj.trans hn').le)
    (Nat.cast_nonneg m)).trans hw

end Chowla.Freeze
end
end

-- Chowla.Freeze.Basic
/-! # Univariate polynomial orbits and frozen samples -/

noncomputable section

noncomputable section
open OAI.Erdos3 Finset
open scoped TensorProduct BigOperators

namespace Chowla.Freeze

abbrev wt (_i : Unit) : ℕ := 1

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
  (D : RationalFilteredNilmanifold L s d)

abbrev Poly := (D.filtration.realification.adaptedPolynomialFiltration wt).Group

/-- Integer values, viewed as a homomorphism on adapted logarithms. -/
def valAt (i : ℕ) : Poly D →* D.RealGroup :=
  (D.filtration.realification.polynomialOrbitEval wt (fun _ => (i:ℤ))).comp
    (D.filtration.realification.polynomialOrbitCoordinates wt).symm.toMonoidHom

def Bounded (a : D.RealGroup) (V : ℝ) : Prop :=
  ∀ i, |(D.basis.baseChange ℝ).repr a.coord i| ≤ V

def Rational (r : D.RealGroup) (V : ℝ) : Prop :=
  ∃ q : ℕ, 0 < q ∧ (q:ℝ) ≤ V ∧
    (D.basis.baseChange ℝ).equivFun r.coord ∈ realDenominatorGrid q

def sample (Φ : D.Space → ℂ) (b : Poly D) (a₀ r₀ : D.RealGroup) (i : ℕ) : ℂ :=
  Φ (QuotientGroup.mk (a₀ * valAt D i b * r₀))

def Weighted (Φ : D.Space → ℂ) (b : Poly D) (H : ℝ) (ℓ : ℕ) (V : ℝ)
    (w : ℕ → ℂ) : Prop :=
  ∃ a₀ r₀ : D.RealGroup, Bounded D a₀ V ∧ Bounded D r₀ V ∧ Rational D r₀ V ∧
    ∃ a t n : ℕ, 0 < t ∧ (t:ℝ) ≤ V ∧ 0 < n ∧ a + t*(n-1) < ℓ ∧ H/V ≤ n ∧
      V⁻¹ ≤ ‖𝔼 j ∈ range n, w (a + t*j) * sample D Φ b a₀ r₀ (a + t*j)‖

variable {D}
variable [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]

def Conclusion (T : D.Niltest wt) (b : Poly D) (H : ℝ) (ℓ : ℕ) (V : ℝ) : Prop :=
  ∃ a₀ r₀ : D.RealGroup, Bounded D a₀ V ∧ Bounded D r₀ V ∧ Rational D r₀ V ∧
    ∃ a t n : ℕ, 0 < t ∧ (t:ℝ) ≤ V ∧ 0 < n ∧ a + t*(n-1) < ℓ ∧ H/V ≤ n ∧
      V⁻¹ ≤ ‖𝔼 j ∈ range n, sample D T.observable b a₀ r₀ (a + t*j)‖

theorem unweighted {T : D.Niltest wt} {b : Poly D} {H V : ℝ} {ℓ : ℕ}
    (hw : Weighted D T.observable b H ℓ V (fun _ => 1)) :
    Conclusion T b H ℓ V := by
  simpa only [Weighted,Conclusion,one_mul] using hw

end Chowla.Freeze
end
end

-- Chowla.Freeze.Transfer
/-! # Retaining an arbitrary weighted signal during freezing -/

noncomputable section

noncomputable section
open OAI.Erdos3 OAI.Erdos3.NilpotentLieBCHGroup Finset
open scoped TensorProduct NNReal BigOperators

namespace Chowla.Freeze

theorem limits (a b c : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ p : ℝ, 0 ≤ p →
      ∃ B : ℝ, 1 ≤ B ∧ Real.exp p ≤ B ∧
        Real.exp p * Real.exp ((p+a)^a) ≤ B ∧
        Real.exp ((p+a)^a) ≤ B ∧ Real.exp ((p+b)^b) ≤ B ∧
        Real.exp ((p+c)^c) ≤ B ∧ 8*B^4 ≤ Real.exp ((p+C)^C) := by
  let X : Polynomial ℕ := Polynomial.X
  let U := X+(X+Polynomial.C a)^a+(X+Polynomial.C b)^b+(X+Polynomial.C c)^c
  obtain ⟨C,hC,hbudget⟩ := exists_natPolynomial_eval_budget (8+4*U)
  refine ⟨C,hC,fun p hp => ?_⟩
  let u := p+(p+a)^a+(p+b)^b+(p+c)^c
  have ha : 0 ≤ (p+a)^a := by positivity
  have hb : 0 ≤ (p+b)^b := by positivity
  have hc : 0 ≤ (p+c)^c := by positivity
  have hs : 8+4*u ≤ (p+C)^C := by
    simpa [U,X,u,Polynomial.eval₂_pow] using hbudget p hp
  refine ⟨Real.exp u,Real.one_le_exp (by unfold u; linarith),
    Real.exp_le_exp.mpr (by unfold u; linarith),?_,
    Real.exp_le_exp.mpr (by unfold u; linarith),
    Real.exp_le_exp.mpr (by unfold u; linarith),
    Real.exp_le_exp.mpr (by unfold u; linarith),?_⟩
  · rw [← Real.exp_add,Real.exp_le_exp]
    unfold u
    linarith
  have h8 : 8 ≤ Real.exp 8 := by linarith [Real.add_one_le_exp 8]
  refine (mul_le_mul_of_nonneg_right h8 (pow_nonneg (Real.exp_pos u).le 4)).trans ?_
  rw [← Real.exp_nat_mul,← Real.exp_add]
  exact Real.exp_le_exp.mpr (by norm_num; exact hs)

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
  (D : RationalFilteredNilmanifold L s d)

lemma dist_change (a a₀ b r r₀ : D.RealGroup)
    (hr : (QuotientGroup.mk r : D.Space) = QuotientGroup.mk r₀) :
    letI := D.metricSpace
    letI := rightMetricSpace (hnil := D.filtration.realification.lowerCentralSeries_eq_bot)
      (D.basis.baseChange ℝ)
    dist (QuotientGroup.mk (a * b * r) : D.Space)
      (QuotientGroup.mk (a₀ * b * r₀)) ≤ dist a a₀ := by
  let := D.metricSpace
  let := rightMetricSpace (hnil := D.filtration.realification.lowerCentralSeries_eq_bot)
    (D.basis.baseChange ℝ)
  have he := congrArg (fun x : D.Space => (a*b) • x) hr
  change (QuotientGroup.mk (a*b*r) : D.Space) = QuotientGroup.mk (a*b*r₀) at he
  rw [he,mul_assoc,mul_assoc]
  let y : D.Space := QuotientGroup.mk (b*r₀)
  have hL : LipschitzWith 1 (fun z : D.RealGroup => z • y) :=
    quotientMetricSpace_lipschitz_orbit (D.basis.baseChange ℝ) D.realLattice
      D.realLattice_closed_discrete.1 y
  change dist (a • y) (a₀ • y) ≤ dist a a₀
  simpa only [NNReal.coe_one,one_mul] using hL.dist_le_mul a a₀

variable {D} {H B V : ℝ} {ℓ t : ℕ}

theorem weighted_of_bounds (T : D.Niltest wt) (E b R : Poly D) (w : ℕ → ℂ)
    (hw : ∀ i < ℓ, ‖w i‖ ≤ 1)
    (hfac : ∀ i < ℓ, T.eval (fun _ => i) =
      sample D T.observable b (valAt D i E) (valAt D i R) i)
    (hB : 1 ≤ B) (hV : 8*B^4 ≤ V) (hH : V ≤ H) (hℓ : H ≤ ℓ*B)
    (hsig : B⁻¹ ≤ ‖𝔼 j ∈ range ℓ, w j * T.eval (fun _ => j)‖)
    (ht : 0 < t) (htB : (t:ℝ) ≤ B)
    (hs : ∀ a < ℓ, Bounded D (valAt D a E) V)
    (hd : ∀ x < ℓ, ∀ y < ℓ, ∀ δ : ℝ, 0 ≤ δ → |(x:ℝ)-y| ≤ ℓ*δ →
      letI := rightMetricSpace (hnil := D.filtration.realification.lowerCentralSeries_eq_bot)
        (D.basis.baseChange ℝ)
      (T.lipBound:ℝ)*dist (valAt D x E) (valAt D y E) ≤ B*δ)
    (hr : ∀ a < ℓ, ∃ r : D.RealGroup, Bounded D r V ∧ Rational D r V ∧
      ∀ j : ℕ, (QuotientGroup.mk (valAt D (a+t*j) R) : D.Space) = QuotientGroup.mk r) :
    Weighted D T.observable b H ℓ V w := by
  have h2 := big hB hV
  obtain ⟨a,n,h⟩ := exists_cell ht htB hB hV hH hℓ hsig
  obtain ⟨r,hbr,hqr,hper⟩ := hr a h.start
  refine ⟨valAt D a E,r,hs _ h.start,hbr,hqr,a,t,n,ht,
    htB.trans (by linarith),h.pos,h.last,h.long,h.retain hB h2 ?_⟩
  intro j hj
  let := D.metricSpace
  let := rightMetricSpace (hnil := D.filtration.realification.lowerCentralSeries_eq_bot)
    (D.basis.baseChange ℝ)
  have hj' := h.lt hj
  rw [hfac _ hj',← mul_sub,norm_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _) (hw _ hj')).trans ?_
  rw [sample,sample,← dist_eq_norm]
  refine (T.lipschitz.dist_le_mul _ _).trans ?_
  exact (mul_le_mul_of_nonneg_left
    (dist_change D _ _ _ _ _ (hper j)) T.lipBound.coe_nonneg).trans
      (hd _ hj' _ h.start _ (by positivity) (h.distance hj))

end Chowla.Freeze
end
end

-- Chowla.Freeze.Coordinates
/-! # Scalar coordinates on a long observation interval

When a polynomial is slow at scale H, passing to an observation window
of length up to exp(p) H costs one exponential factor per degree.
-/

noncomputable section

noncomputable section
open OAI.Erdos3 OAI.Erdos3.VectorPolynomial Finset
open scoped TensorProduct BigOperators

namespace Chowla.Freeze
variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
  (D : RationalFilteredNilmanifold L s d)

def coord (g : Poly D) (k : Fin d) : MvPolynomial Unit ℝ :=
  coordinate (((D.basis.baseChange ℝ).coord k).toAddMonoidHom)
    (g.coord : VectorPolynomial Unit ℚ (ℝ ⊗[ℚ] L))

lemma coord_degree (g : Poly D) (k : Fin d) : (coord D g k).totalDegree ≤ s :=
  (degreeLE_one_iff_basis_totalDegree (D.basis.baseChange ℝ) s _).mp
    ((D.filtration.realification.polynomialOrbitCoordinates wt).symm g).degreeLE k

lemma coord_value (g : Poly D) (k : Fin d) (x : ℕ) :
    (D.basis.baseChange ℝ).repr (valAt D x g).coord k =
      MvPolynomial.eval (fun _ => (x:ℝ)) (coord D g k) := by
  let G : VectorPolynomial Unit ℚ (ℝ ⊗[ℚ] L) := g.coord.val
  have he : eval₂ (fun _ : Unit => (x:ℝ)) G = eval (fun _ => ((x:ℤ):ℚ)) G := by
    simpa only [map_natCast,Int.cast_natCast] using
      eval₂_algebraMap (S := ℝ) (fun _ => ((x:ℤ):ℚ)) G
  change (D.basis.baseChange ℝ).coord k (eval (fun _ => ((x:ℤ):ℚ)) G) = _
  rw [← he,coordinate_eval₂]
  rfl

def terms (s : ℕ) : ℕ := (s+1) * 2^s

lemma coord_count (g : Poly D) (k : Fin d) : (coord D g k).support.card ≤ terms s := by
  simpa only [Fintype.card_unit,terms,one_add_one_eq_two] using
    polynomial_support_card_le _ (coord_degree D g k)

private lemma scale (a : ℝ) (α : Unit →₀ ℕ) :
    monomialScale (fun _ => a) α = a ^ Finsupp.weight wt α := by
  classical
  simp only [monomialScale, Finsupp.prod,prod_pow_eq_pow_sum,
    Finsupp.weight_apply,Finsupp.sum,smul_eq_mul,wt,mul_one]

variable {D} {H N p δ : ℝ} {g : Poly D}

lemma rescale (hp : 0 ≤ p) (hH : 0 < H) (hN : 0 < N) (hNH : N ≤ Real.exp p * H)
    (hg : D.filtration.PolynomialSlowBound D.basis wt (fun _ => H) (Real.exp p) g)
    (α : Unit →₀ ℕ) (k : Fin d) :
    |(coord D g k).coeff α| ≤
      Real.exp (p + s * p) / monomialScale (fun _ => N) α := by
  rw [coord, coeff_coordinate]
  by_cases h : s < Finsupp.weight wt α
  · have hz : coefficients (g.coord : VectorPolynomial Unit ℚ (ℝ ⊗[ℚ] L)) α = 0 :=
      ((D.filtration.realification.polynomialOrbitCoordinates wt).symm g).degreeLE α h
    rw [hz,map_zero,abs_zero,scale]
    positivity
  apply (hg α k).trans
  apply (div_le_div_iff₀
    (monomialScale_pos (fun _ => H) (fun _ => hH) α)
    (monomialScale_pos (fun _ => N) (fun _ => hN) α)).mpr
  rw [scale,scale,Real.exp_add,Real.exp_nat_mul,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  refine (pow_le_pow_left₀ hN.le hNH _).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (Real.one_le_exp hp)
    (le_of_not_gt h)) (by positivity)

lemma slow_size (hp : 0 ≤ p) (hH : 0 < H) (hN : 0 < N) (hNH : N ≤ Real.exp p * H)
    (hg : D.filtration.PolynomialSlowBound D.basis wt (fun _ => H) (Real.exp p) g)
    {x : ℕ} (hx : (x:ℝ) ≤ N) :
    Bounded D (valAt D x g) (terms s * Real.exp (p + s*p)) := by
  intro k
  rw [coord_value]
  have hv : ∀ _i : Unit, |(x:ℝ)| ≤ N := fun _ => (abs_of_nonneg (Nat.cast_nonneg x)).trans_le hx
  exact (abs_eval_le_scaled_box_bound _ _ _ (fun _ => hN) (Real.exp_pos _).le
    (fun α => rescale hp hH hN hNH hg α k) hv).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (coord_count D g k)) (Real.exp_pos _).le)

lemma slow_difference (hp : 0 ≤ p) (hH : 0 < H) (hN : 0 < N) (hNH : N ≤ Real.exp p * H)
    (hg : D.filtration.PolynomialSlowBound D.basis wt (fun _ => H) (Real.exp p) g)
    {x y : ℕ} (hx : (x:ℝ) ≤ N) (hy : (y:ℝ) ≤ N) (hδ : 0 ≤ δ)
    (hxy : |(x:ℝ)-y| ≤ N*δ) (k : Fin d) :
    |(D.basis.baseChange ℝ).repr (valAt D x g).coord k -
      (D.basis.baseChange ℝ).repr (valAt D y g).coord k| ≤
      terms s * Real.exp (p+s*p) * s * δ := by
  rw [coord_value,coord_value]
  have hv : ∀ _i : Unit, |(x:ℝ)| ≤ N := fun _ => (abs_of_nonneg (Nat.cast_nonneg x)).trans_le hx
  have hw : ∀ _i : Unit, |(y:ℝ)| ≤ N := fun _ => (abs_of_nonneg (Nat.cast_nonneg y)).trans_le hy
  have hu := abs_eval_sub_eval_scaled_box_bound _ _ _ _ (fun _ => hN) (Real.exp_pos _).le hδ
    (fun α => rescale hp hH hN hNH hg α k) hv hw (fun _ => hxy) (coord_degree D g k)
  rw [Fintype.card_unit,Nat.cast_one,mul_one] at hu
  exact hu.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (coord_count D g k)) (Real.exp_pos _).le)
    (Nat.cast_nonneg s)) hδ)

end Chowla.Freeze
end
end

-- Chowla.Freeze.Maps
/-! # Quantitative maps on the common lattice cover -/

noncomputable section

noncomputable section
open OAI.Erdos3 OAI.Erdos3.NilpotentLieBCHGroup
open scoped TensorProduct NNReal

namespace Chowla.Freeze

variable {K L : Type*} [LieRing K] [LieAlgebra ℚ K] [LieRing L] [LieAlgebra ℚ L]
  [TopologicalSpace (ℝ ⊗[ℚ] K)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] K)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] K)] [T2Space (ℝ ⊗[ℚ] K)]
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
  {s d e : ℕ} (E : RationalFilteredNilmanifold K s e) (D : RationalFilteredNilmanifold L s d)
  (ι : K →ₗ⁅ℚ⁆ L)

abbrev incl : E.RealGroup →* D.RealGroup :=
  realificationMap (hnil := E.filtration.lowerCentralSeries_eq_bot)
    (hM := D.filtration.lowerCentralSeries_eq_bot) ι

def Compatible (q : ℕ) : Prop :=
  ∀ r : D.RealGroup, (D.basis.baseChange ℝ).equivFun r.coord ∈ realDenominatorGrid q →
    ∀ x ∈ E.realLattice, r⁻¹ * incl E D ι x * r ∈ D.realLattice

def Maps (q : ℕ) (U V : ℝ) : Prop :=
  ∀ a r : D.RealGroup, Bounded D a U →
    (D.basis.baseChange ℝ).equivFun r.coord ∈ realDenominatorGrid q →
      ∃ f : E.Space → D.Space,
        (letI := E.metricSpace
         letI := D.metricSpace
         ∀ x y, dist (f x) (f y) ≤ V * dist x y) ∧
        ∀ x : E.RealGroup, f (QuotientGroup.mk x) = QuotientGroup.mk (a * incl E D ι x * r)

theorem exists_maps (s k : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {K L : Type*} [LieRing K] [LieAlgebra ℚ K] [LieRing L] [LieAlgebra ℚ L]
      [TopologicalSpace (ℝ ⊗[ℚ] K)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] K)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] K)] [T2Space (ℝ ⊗[ℚ] K)]
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      {d e : ℕ} (E : RationalFilteredNilmanifold K s e) (D : RationalFilteredNilmanifold L s d)
      (ι : K →ₗ⁅ℚ⁆ L) (p : ℝ), 0 ≤ p → (e:ℝ) ≤ p → D.GeometryComplexityLE p →
      (∀ i j, rationalLogHeight (D.basis.repr (ι (E.basis j)) i) ≤ p) →
      ∀ q : ℕ, Compatible E D ι q →
      Maps E D ι q (Real.exp ((p+k)^k)) (Real.exp ((p+C)^C)) := by
  obtain ⟨a,_,hleft⟩ := exists_uniform_left_lipschitz_exp_bound s k
  let T : Polynomial ℕ := Polynomial.X + 1 + Polynomial.C k
  obtain ⟨C,hC,hbudget⟩ := exists_natPolynomial_eval_budget
    ((T + Polynomial.C a)^a + (T+2)^2)
  refine ⟨C,hC,?_⟩
  intro K L _ _ _ _ _ _ _ _ _ _ _ _ d e E D ι p hp he hD hι q hq
  let t := p + 1 + k
  have ht1 : p+1 ≤ t := le_add_of_nonneg_right (Nat.cast_nonneg k)
  have hpt : p ≤ t := (le_add_of_nonneg_right zero_le_one).trans ht1
  have ht := hp.trans hpt
  have hs : (t+a)^a + (t+2)^2 ≤ (p+C)^C := by
    simpa [T,t,Polynomial.eval₂_pow] using hbudget p hp
  have hH := (ceil_exp_le_exp_add_one hp).trans (Real.exp_le_exp.mpr ht1)
  have he' : (Fintype.card (Fin e):ℝ) ≤ t := by simpa only [Fintype.card_fin] using he.trans hpt
  have hd' : (Fintype.card (Fin d):ℝ) ≤ t := by simpa only [Fintype.card_fin] using hD.1.trans hpt
  let := rightMetricSpace (hnil := E.filtration.realification.lowerCentralSeries_eq_bot)
    (E.basis.baseChange ℝ)
  let := rightMetricSpace (hnil := D.filtration.realification.lowerCentralSeries_eq_bot)
    (D.basis.baseChange ℝ)
  obtain ⟨A,_,ha,hA⟩ := hleft (D.basis.baseChange ℝ) (lieStructureConstants D.basis)
    ⌈Real.exp p⌉₊ t D.filtration.realification.lowerCentralSeries_eq_bot
    (fun i j k => (realLieBasis_structure D.basis i j k).symm)
    ht hd' hH (fun i j k => rationalHeightLE_ceil_exp (hD.2.2.1 i j k))
  obtain ⟨B,_,hb,hB⟩ := exists_realificationMap_lipschitz_exp_bound
    (hnil := E.filtration.lowerCentralSeries_eq_bot) (hM := D.filtration.lowerCentralSeries_eq_bot)
    E.basis D.basis ι ⌈Real.exp p⌉₊ ht he' hd' hH (fun i j => rationalHeightLE_ceil_exp (hι i j))
  have hAB : ((A*B:ℝ≥0):ℝ) ≤ Real.exp ((p+C)^C) := by
    refine (mul_le_mul ha hb B.coe_nonneg (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr hs
  intro x r hx hr
  have hx' := hA x (fun i => (hx i).trans
    (Real.exp_le_exp.mpr (pow_le_pow_left₀ (by positivity) (by unfold t; linarith) _)))
  let : FiniteDimensional ℝ (ℝ ⊗[ℚ] K) := (E.basis.baseChange ℝ).finiteDimensional_of_finite
  let : FiniteDimensional ℝ (ℝ ⊗[ℚ] L) := (D.basis.baseChange ℝ).finiteDimensional_of_finite
  let := rightMetricSpace_isIsometricSMul
    (hnil := E.filtration.realification.lowerCentralSeries_eq_bot) (E.basis.baseChange ℝ)
  let := rightMetricSpace_isIsometricSMul
    (hnil := D.filtration.realification.lowerCentralSeries_eq_bot) (D.basis.baseChange ℝ)
  let f := frozenCosetMap E.realLattice D.realLattice (incl E D ι) x r (hq r hr)
  let := E.metricSpace
  let := D.metricSpace
  have hf : LipschitzWith (A*B) f :=
    lipschitz_frozenCosetMap E.realLattice D.realLattice E.realLattice_closed_discrete.1
      D.realLattice_closed_discrete.1 _ x r (hq r hr) hB hx'
  exact ⟨f,fun y z => (hf.dist_le_mul y z).trans (mul_le_mul_of_nonneg_right hAB dist_nonneg),
    fun _ => rfl⟩

end Chowla.Freeze
end
end

-- Chowla.Freeze.Grid
/-! # Integer arguments of a rational vector polynomial -/

noncomputable section

noncomputable section
open OAI.Erdos3 OAI.Erdos3.VectorPolynomial Finset
open scoped TensorProduct BigOperators

namespace Chowla.Freeze
variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s d q : ℕ}
  {D : RationalFilteredNilmanifold L s d} {g : Poly D}

lemma grid_coeff (hg : D.filtration.PolynomialRationalGrid D.basis wt q g)
    (k : Fin d) (α : Unit →₀ ℕ) :
    ∃ u : ℤ, (u:ℝ) = (q:ℝ)*(coord D g k).coeff α := by
  obtain ⟨a,ha⟩ := hg
  refine ⟨a (α,k),?_⟩
  rw [coord,coeff_coordinate]
  exact congrFun ha (α,k)

lemma grid_value (hg : D.filtration.PolynomialRationalGrid D.basis wt q g) (x : ℕ) :
    (D.basis.baseChange ℝ).equivFun (valAt D x g).coord ∈ realDenominatorGrid q := by
  classical
  choose a ha using grid_coeff hg
  refine ⟨fun k => ∑ α ∈ (coord D g k).support, a k α * (x:ℤ) ^ α (),?_⟩
  funext k
  change (((∑ α ∈ (coord D g k).support, a k α * (x:ℤ)^α ()):ℤ):ℝ) =
    (q:ℝ)*(D.basis.baseChange ℝ).repr (valAt D x g).coord k
  rw [coord_value,MvPolynomial.eval_eq',mul_sum]
  simp only [Int.cast_sum,Int.cast_mul,Int.cast_pow,Int.cast_natCast,Fintype.prod_unique]
  refine sum_congr rfl (fun α _ => ?_)
  rw [ha k α]
  ring

lemma coord_rational (hq : 0 < q) (hg : D.filtration.PolynomialRationalGrid D.basis wt q g)
    (k : Fin d) :
    ∃ P : MvPolynomial Unit ℚ, P.totalDegree ≤ s ∧ (∀ α, (P.coeff α).den ∣ q) ∧
      P.map (algebraMap ℚ ℝ) = coord D g k := by
  classical
  choose u hu using grid_coeff hg k
  let P := ∑ α ∈ (coord D g k).support, MvPolynomial.monomial α ((u α : ℚ) / q)
  have hcoeff (α : Unit →₀ ℕ) :
      P.coeff α = if α ∈ (coord D g k).support then (u α:ℚ)/q else 0 := by
    simp [P,MvPolynomial.coeff_monomial]
  have heq : P.map (algebraMap ℚ ℝ) = coord D g k := by
    ext α
    rw [MvPolynomial.coeff_map,hcoeff]
    split_ifs with h
    · rw [map_div₀,map_intCast,map_natCast]
      exact (div_eq_iff (Nat.cast_ne_zero.mpr hq.ne')).mpr
        ((hu α).trans (mul_comm _ _))
    · rw [map_zero,MvPolynomial.notMem_support_iff.mp h]
  refine ⟨P,?_,?_,heq⟩
  · have ht := coord_degree D g k
    rw [← heq,MvPolynomial.totalDegree,
      MvPolynomial.support_map_of_injective _ (algebraMap ℚ ℝ).injective] at ht
    exact ht
  intro α
  rw [hcoeff]
  split_ifs
  · have hd := Rat.den_dvd (u α) (q:ℤ)
    rw [Rat.divInt_eq_div,Int.cast_natCast] at hd
    exact Int.natCast_dvd_natCast.mp hd
  · simp

end Chowla.Freeze
end
end

-- Chowla.Freeze.Slow
/-! # Metric estimates for the left polynomial factor -/

noncomputable section

noncomputable section
open OAI.Erdos3 OAI.Erdos3.NilpotentLieBCHGroup
open scoped TensorProduct NNReal

namespace Chowla.Freeze

private def cost (s : ℕ) (p : ℝ) : ℝ :=
  p + 1 + (p+s*p) + (terms s:ℝ) + s

private lemma cost_bounds (s : ℕ) {p : ℝ} (hp : 0 ≤ p) :
    p+1 ≤ cost s p ∧
    (terms s:ℝ)*Real.exp (p+s*p) ≤ Real.exp (cost s p) ∧
    (terms s:ℝ)*Real.exp (p+s*p)*s ≤ Real.exp (cost s p) := by
  have ht : (terms s:ℝ) ≤ Real.exp (terms s) := by linarith [Real.add_one_le_exp (terms s)]
  have hs : (s:ℝ) ≤ Real.exp s := by linarith [Real.add_one_le_exp s]
  have hu := mul_le_mul_of_nonneg_right ht (Real.exp_pos (p+s*p)).le
  have hsp : 0 ≤ (s:ℝ)*p := by positivity
  unfold cost
  refine ⟨by linarith [Nat.cast_nonneg (α := ℝ) (terms s),Nat.cast_nonneg (α := ℝ) s],
    hu.trans ?_,(mul_le_mul hu hs (Nat.cast_nonneg s) (by positivity)).trans ?_⟩
  · rw [← Real.exp_add, Real.exp_le_exp]
    linarith [Nat.cast_nonneg (α := ℝ) s]
  · rw [← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
    linarith

theorem exists_slow (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {L : Type*} [LieRing L] [LieAlgebra ℚ L]
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      {d : ℕ} (D : RationalFilteredNilmanifold L s d)
      (p H N : ℝ), 0 ≤ p → D.GeometryComplexityLE p → 0 < H → 0 < N →
      N ≤ Real.exp p * H → ∀ E : Poly D,
      D.filtration.PolynomialSlowBound D.basis wt (fun _ => H) (Real.exp p) E →
      (∀ x : ℕ, (x:ℝ) ≤ N → Bounded D (valAt D x E) (Real.exp ((p+C)^C))) ∧
      ∀ x y : ℕ, (x:ℝ) ≤ N → (y:ℝ) ≤ N → ∀ δ : ℝ, 0 ≤ δ → |(x:ℝ)-y| ≤ N*δ →
        letI := rightMetricSpace (hnil := D.filtration.realification.lowerCentralSeries_eq_bot)
          (D.basis.baseChange ℝ)
        dist (valAt D x E) (valAt D y E) ≤ Real.exp ((p+C)^C)*δ := by
  obtain ⟨a,_,hbch⟩ := exists_bchBoxMetricConstant_exp_bound s 1
  let X : Polynomial ℕ := Polynomial.X
  let U := X + 1 + (X + Polynomial.C s * X) + Polynomial.C (terms s) + Polynomial.C s
  obtain ⟨C,hC,hbudget⟩ := exists_natPolynomial_eval_budget (U + (U + Polynomial.C a)^a)
  refine ⟨C,hC,?_⟩
  intro L _ _ _ _ _ _ d D p H N hp hD hH hN hNH E hE
  let u := cost s p
  obtain ⟨hu,hsize,hdiff⟩ := cost_bounds s hp
  have hpu : p ≤ u := (le_add_of_nonneg_right zero_le_one).trans hu
  have hup := hp.trans hpu
  have htotal : u + (u+a)^a ≤ (p+C)^C := by
    simpa [U,X,u,cost,Polynomial.eval₂_pow] using hbudget p hp
  let B : ℝ≥0 := ⟨Real.exp u,(Real.exp_pos _).le⟩
  have hB : 1 ≤ B := Real.one_le_exp hup
  have hx (x : ℕ) (h : (x:ℝ) ≤ N) : Bounded D (valAt D x E) B :=
    fun k => (slow_size hp hH hN hNH hE h k).trans hsize
  have hb := hbch d ⌈Real.exp p⌉₊ B u hup (hD.1.trans hpu)
    ((ceil_exp_le_exp_add_one hp).trans (Real.exp_le_exp.mpr hu))
    (by rw [pow_one]; exact Real.exp_le_exp.mpr (by linarith : u ≤ u+2))
  constructor
  · intro x h k
    exact (hx x h k).trans (Real.exp_le_exp.mpr
      ((le_add_of_nonneg_right (by positivity : 0 ≤ (u+a)^a)).trans htotal))
  intro x y hxn hyn δ hδ hxy
  have h := dist_le_bchBoxMetricConstant (D.basis.baseChange ℝ) (lieStructureConstants D.basis)
    (fun i j k => (realLieBasis_structure D.basis i j k).symm)
    (fun i j k => rationalHeightLE_ceil_exp (hD.2.2.1 i j k)) B hB
    (mul_nonneg (Real.exp_pos u).le hδ) (valAt D x E) (valAt D y E) (hx _ hxn) (hx _ hyn)
    (fun i => (slow_difference hp hH hN hNH hE hxn hyn hδ hxy i).trans
      (mul_le_mul_of_nonneg_right hdiff hδ))
  rw [Fintype.card_fin,← mul_assoc] at h
  refine h.trans (mul_le_mul_of_nonneg_right ?_ hδ)
  refine (mul_le_mul_of_nonneg_right hb (Real.exp_pos u).le).trans ?_
  rw [← Real.exp_add,add_comm _ u]
  exact Real.exp_le_exp.mpr htotal

end Chowla.Freeze
end
end

-- Chowla.Freeze.Cover
/-! # A common lattice for every right factor of one denominator

First shrink the target lattice to lie in every rational conjugate.
Then take a single controlled source cover for that target. Neither
choice uses the coefficients of an individual trajectory.
-/

noncomputable section

noncomputable section
open OAI.Erdos3 OAI.Erdos3.RationalFilteredNilmanifold
open OAI.Erdos3.NilpotentLieBCHGroup
open scoped TensorProduct

namespace Chowla.Freeze

variable {K L : Type*} [LieRing K] [LieAlgebra ℚ K] [LieRing L] [LieAlgebra ℚ L]
  {s d e : ℕ} (B : RationalFilteredNilmanifold K s e) (D : RationalFilteredNilmanifold L s d)
  (ι : K →ₗ⁅ℚ⁆ L)

private def stable (q : ℕ) : Subgroup D.filtration.Group :=
  ⨅ z : {z : D.filtration.Group // D.basis.equivFun z.coord ∈ denominatorGrid q},
    D.lattice.map (MulAut.conj z.val).toMonoidHom

private lemma compatible {q : ℕ} (hq : 0 < q)
    (hb : B.lattice ≤ (stable D q).comap
      (mapOfSteps (hL := B.filtration.lowerCentralSeries_eq_bot)
        (hM := D.filtration.lowerCentralSeries_eq_bot) ι)) : Compatible B D ι q := by
  intro r hr x hx
  obtain ⟨z,hz,rfl⟩ := (realification_grid_iff
    (hnil := D.filtration.lowerCentralSeries_eq_bot) D.basis q hq r).mp hr
  obtain ⟨y,hy,rfl⟩ := Subgroup.mem_map.mp hx
  let f := mapOfSteps (hL := B.filtration.lowerCentralSeries_eq_bot)
    (hM := D.filtration.lowerCentralSeries_eq_bot) ι
  have hm : f y ∈ stable D q := hb hy
  have hz' := Subgroup.mem_iInf.mp hm ⟨z,hz⟩
  obtain ⟨v,hv,he⟩ := Subgroup.mem_map.mp hz'
  have hv' : z⁻¹ * f y * z = v := by
    rw [← he]
    change z⁻¹ * (z*v*z⁻¹) * z = v
    group
  unfold incl
  rw [realificationMap_realificationHom_ofSteps,← map_inv,← map_mul,← map_mul]
  exact Subgroup.mem_map.mpr ⟨v,hv,congrArg realificationHom hv'.symm⟩

theorem exists_cover (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {K L : Type*} [LieRing K] [LieAlgebra ℚ K] [LieRing L] [LieAlgebra ℚ L]
      {d e : ℕ} (B : RationalFilteredNilmanifold K s e) (D : RationalFilteredNilmanifold L s d)
      (ι : K →ₗ⁅ℚ⁆ L) (p : ℝ),
      0 ≤ p → B.GeometryComplexityLE p → D.GeometryComplexityLE p →
      (∀ i j, rationalLogHeight (D.basis.repr (ι (B.basis j)) i) ≤ p) →
      ∀ q : ℕ, 0 < q → (q:ℝ) ≤ Real.exp p →
        ∃ E : RationalFilteredNilmanifold K s e,
          E.filtration = B.filtration ∧ E.basis = B.basis ∧
          E.GeometryComplexityLE ((p+C)^C) ∧ Compatible E D ι q := by
  obtain ⟨a,_,hconj⟩ := exists_uniform_conjugated_inner_grid s
  obtain ⟨b,_,hsource⟩ := exists_intrinsic_source_cover
  let X : Polynomial ℕ := Polynomial.X
  let U := X+1+(X+1+Polynomial.C a)^a
  let W := U+(U+2)^2
  obtain ⟨C,hC,hbud⟩ := exists_natPolynomial_eval_budget ((W+Polynomial.C b)^b)
  refine ⟨C,hC,?_⟩
  intro K L _ _ _ _ d e B D ι p hp hB hD hι q hq hqp
  have hpp : p ≤ p+1 := le_add_of_nonneg_right zero_le_one
  have he1 := Real.exp_le_exp.mpr hpp
  obtain ⟨m,hm,hmb,hmg⟩ := hconj D.basis D.filtration.lowerCentralSeries_eq_bot
    D.lattice D.grid q ⌈Real.exp p⌉₊ (p+1) D.grid_pos hq D.inner_grid (hp.trans hpp)
    (by simpa only [Fintype.card_fin] using hD.1.trans hpp)
    (ceil_exp_le_exp_add_one hp) (fun i j k => rationalHeightLE_ceil_exp (hD.2.2.1 i j k))
    (hD.2.1.trans he1) (hqp.trans he1)
  have ht : scaledIntegerGrid m ⊆ bchSubgroupCoordinates D.basis (stable D q) := by
    intro x hx
    change (⟨D.basis.equivFun.symm x⟩ : D.filtration.Group) ∈ stable D q
    exact Subgroup.mem_iInf.mpr (fun z => hmg z.val z.property hx)
  let u := p+1+(p+1+a)^a
  have hpu : p ≤ u := hpp.trans (le_add_of_nonneg_right (by positivity))
  have hu := hp.trans hpu
  obtain ⟨Λ,hΛ,_,_,_,_,_,N,hN,hNb,hin,hout⟩ :=
    D.filtration.exists_normal_cover_exp_quadratic D.basis D.lattice (stable D q)
      D.grid m D.grid_pos hm D.inner_grid D.outer_grid ht hu
      (by simpa only [Fintype.card_fin] using hD.1.trans hpu)
      (hD.2.1.trans (Real.exp_le_exp.mpr hpu))
      (hmb.trans (Real.exp_le_exp.mpr (le_add_of_nonneg_left (hp.trans hpp))))
  let w := u+(u+2)^2
  have hpw : p ≤ w := hpu.trans (le_add_of_nonneg_right (sq_nonneg _))
  let D' := D.withLattice Λ N hN hin hout
  have hD' : D'.GeometryComplexityLE w := D.withLattice_geometry Λ N hN hin hout hD hpw
    (hNb.trans (Real.exp_le_exp.mpr (le_add_of_nonneg_left hu)))
  obtain ⟨Γ,_,_,_,_,_,k,hk,ki,ko,hE,hΓ⟩ :=
    hsource B D' ι (hp.trans hpw) (hB.mono B hpw) hD' (fun i j => (hι i j).trans hpw)
  let E := B.withLattice Γ k hk ki ko
  have htotal : (w+b)^b ≤ (p+C)^C := by
    simpa [X,W,U,u,w,Polynomial.eval₂_pow] using hbud p hp
  refine ⟨E,rfl,rfl,hE.mono E htotal,compatible E D ι hq ?_⟩
  exact fun _ hx => hΛ (hΓ hx)

end Chowla.Freeze
end
end

-- Chowla.Freeze.Period
/-! # A common period for rational right factors -/

noncomputable section

noncomputable section
open OAI.Erdos3

namespace Chowla.Freeze
variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s d q : ℕ}
  (D : RationalFilteredNilmanifold L s d)

def period (q : ℕ) := uniformPolynomialBCHPeriod (σ := Unit) D.basis s s D.grid q

lemma periodic {g : Poly D} (hq : 0 < q)
    (hg : D.filtration.PolynomialRationalGrid D.basis wt q g)
    (x y : ℕ) (hxy : x % period D q = y % period D q) :
    (QuotientGroup.mk (valAt D x g) : D.Space) = QuotientGroup.mk (valAt D y g) := by
  classical
  choose P hdeg hden hcast using coord_rational hq hg
  have he (n : ℕ) : realPolynomialBCHMap
      (hnil := D.filtration.realification.lowerCentralSeries_eq_bot)
      (D.basis.baseChange ℝ) P (fun _ => (((n:ℤ):ℝ))) = valAt D n g := by
    apply NilpotentLieBCHGroup.ext
    apply (D.basis.baseChange ℝ).equivFun.injective
    rw [realPolynomialBCHMap_coordinates]
    funext k
    rw [Int.cast_natCast]
    change MvPolynomial.aeval (fun _ => (n:ℝ)) (P k) =
      (D.basis.baseChange ℝ).repr (valAt D n g).coord k
    rw [coord_value,← hcast k,MvPolynomial.eval_map]
    rfl
  rw [← he x,← he y]
  exact (realPolynomialBCHMap_uniform_cosets D.basis D.filtration.lowerCentralSeries_eq_bot
    D.lattice s D.grid q P hdeg hden D.inner_grid (fun _ => (x:ℤ)) (fun _ => (y:ℤ))
      (fun _ => Nat.modEq_iff_dvd.mp (show y ≡ x [MOD period D q] from hxy.symm))).1

theorem exists_period (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {L : Type*} [LieRing L] [LieAlgebra ℚ L] {d : ℕ}
      (D : RationalFilteredNilmanifold L s d) (p : ℝ), 1 ≤ p → D.GeometryComplexityLE p →
      ∀ q : ℕ, 0 < q → (q:ℝ) ≤ Real.exp p →
        ∃ t : ℕ, 0 < t ∧ (t:ℝ) ≤ Real.exp ((p+C)^C) ∧ ∀ g : Poly D,
          D.filtration.PolynomialRationalGrid D.basis wt q g → ∀ x y : ℕ, x % t = y % t →
          (QuotientGroup.mk (valAt D x g) : D.Space) = QuotientGroup.mk (valAt D y g) := by
  obtain ⟨a,_,hper⟩ := exists_uniformPolynomialBCHPeriod_exp_bound s s
  obtain ⟨C,hC,hbudget⟩ := exists_natPolynomial_eval_budget
    ((Polynomial.X+1+Polynomial.C a)^a)
  refine ⟨C,hC,?_⟩
  intro L _ _ d D p hp hD q hq hqp
  refine ⟨period D q, uniformPolynomialBCHPeriod_pos D.basis s s D.grid q D.grid_pos hq,
    ?_, fun _ hg => periodic D hq hg⟩
  have hp0 := zero_le_one.trans hp
  have hp1 : p ≤ p+1 := le_add_of_nonneg_right zero_le_one
  have h1 := Real.exp_le_exp.mpr hp1
  refine (hper (σ := Unit) D.basis D.grid ⌈Real.exp p⌉₊ q (p+1) (hp0.trans hp1)
    (by simpa only [Fintype.card_fin] using hD.1.trans hp1)
    (by simpa only [Fintype.card_unit,Nat.cast_one] using hp.trans hp1)
    (ceil_exp_le_exp_add_one hp0) (hD.2.1.trans h1) (hqp.trans h1)
    (fun i j k => rationalHeightLE_ceil_exp (hD.2.2.1 i j k))).trans (Real.exp_le_exp.mpr ?_)
  simpa [Polynomial.eval₂_pow] using hbudget p hp0

end Chowla.Freeze
end
end

-- Chowla.Freeze.Native
/-! # Quantitative freezing on one long arithmetic progression

The weighted form only needs an equality of observable values on the
input interval, so the factorization may hold modulo a lattice factor.
-/

noncomputable section

noncomputable section
open OAI.Erdos3 OAI.Erdos3.RationalFilteredNilmanifold Finset
open scoped TensorProduct BigOperators

namespace Chowla.Freeze

theorem exists_weighted (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {L : Type*} [LieRing L] [LieAlgebra ℚ L]
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      {d : ℕ} (D : RationalFilteredNilmanifold L s d) (T : D.Niltest wt)
      (E b R : Poly D) (H : ℝ) (ℓ : ℕ) (p : ℝ) (m : ℕ) (w : ℕ → ℂ),
      1 ≤ p → Real.exp ((p+C)^C) ≤ H → Real.exp (-p)*H ≤ ℓ → (ℓ:ℝ) ≤ Real.exp p*H →
      T.ComplexityLE p → (∀ i < ℓ, ‖w i‖ ≤ 1) →
      (∀ i < ℓ, T.eval (fun _ => i) = sample D T.observable b (valAt D i E) (valAt D i R) i) →
      D.filtration.PolynomialSlowBound D.basis wt (fun _ => H) (Real.exp p) E →
      D.filtration.PolynomialRationalGrid D.basis wt m R → 0 < m → (m:ℝ) ≤ Real.exp p →
      Real.exp (-p) ≤ ‖𝔼 j ∈ range ℓ, w j * T.eval (fun _ => j)‖ →
      Weighted D T.observable b H ℓ (Real.exp ((p+C)^C)) w := by
  obtain ⟨a,_,hslow⟩ := exists_slow s
  obtain ⟨b',_,hperiod⟩ := exists_period s
  obtain ⟨c,_,hreps⟩ := exists_intrinsic_rational_representatives s
  obtain ⟨C,hC,hlim⟩ := limits a b' c
  refine ⟨C,hC,?_⟩
  intro L _ _ _ _ _ _ d D T E b R H ℓ p m w hp hH hlo hhi hT hw hf hE hR hm hmp hsig
  have hp0 := zero_le_one.trans hp
  have hh := (Real.exp_pos _).trans_le hH
  have hℓ := (mul_pos (Real.exp_pos _) hh).trans_le hlo
  obtain ⟨B,hB,hpB,hprod,ha,hb,hc,hV⟩ := hlim p hp0
  have hBV : B ≤ Real.exp ((p+C)^C) := by linarith only [hB,big hB hV]
  obtain ⟨hsize,hdist⟩ := hslow D p H ℓ hp0 hT.1 hh hℓ hhi E hE
  obtain ⟨t,ht,htb,htp⟩ := hperiod D p hp hT.1 m hm hmp
  obtain ⟨q,hq,hqb,hrep⟩ := hreps D p hp0 hT.1 m hm hmp
  rw [Real.exp_neg] at hlo hsig
  have hlow : H ≤ ℓ*B := by
    have h := (inv_mul_le_iff₀ (Real.exp_pos p)).mp hlo
    rw [mul_comm] at h
    exact h.trans (mul_le_mul_of_nonneg_left hpB (Nat.cast_nonneg ℓ))
  have hsignal := (inv_anti₀ (Real.exp_pos _) hpB).trans hsig
  refine weighted_of_bounds T E b R w hw hf hB hV hH hlow hsignal ht (htb.trans hb)
    (fun x hx i => (hsize x (Nat.cast_le.mpr hx.le) i).trans (ha.trans hBV)) ?_ ?_
  · intro x hx y hy δ hδ hxy
    have hlip : (T.lipBound:ℝ) ≤ Real.exp p := by
      linarith only [Niltest.observable_budget hT,T.normBound.coe_nonneg]
    have hh' := hdist x y (Nat.cast_le.mpr hx.le) (Nat.cast_le.mpr hy.le) δ hδ hxy
    refine (mul_le_mul_of_nonneg_left hh' T.lipBound.coe_nonneg).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_right hlip (Real.exp_pos _).le).trans hprod) hδ
  intro x _
  obtain ⟨r,hbr,hgr,γ,hγ,he⟩ := (hrep _ (grid_value hR x)).1
  refine ⟨r,fun i => (hbr i).trans (hc.trans hBV),⟨q,hq,hqb.trans (hc.trans hBV),hgr⟩,?_⟩
  intro j
  refine (htp R hR (x+t*j) x (Nat.add_mul_mod_self_left _ _ _)).trans ?_
  rw [he]
  exact QuotientGroup.mk_mul_of_mem _ hγ

theorem exists_freezing (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {L : Type*} [LieRing L] [LieAlgebra ℚ L]
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      {d : ℕ} (D : RationalFilteredNilmanifold L s d) (T : D.Niltest wt)
      (E b R : Poly D) (H : ℝ) (ℓ : ℕ) (p : ℝ) (m : ℕ),
      1 ≤ p → Real.exp ((p+C)^C) ≤ H → Real.exp (-p)*H ≤ ℓ → (ℓ:ℝ) ≤ Real.exp p*H →
      T.ComplexityLE p → E*b*R = D.filtration.realification.polynomialOrbitCoordinates wt T.orbit →
      D.filtration.PolynomialSlowBound D.basis wt (fun _ => H) (Real.exp p) E →
      D.filtration.PolynomialRationalGrid D.basis wt m R → 0 < m → (m:ℝ) ≤ Real.exp p →
      Real.exp (-p) ≤ ‖𝔼 j ∈ range ℓ, T.eval (fun _ => j)‖ →
      Conclusion T b H ℓ (Real.exp ((p+C)^C)) := by
  obtain ⟨C,hC,h⟩ := exists_weighted s
  refine ⟨C,hC,?_⟩
  intro L _ _ _ _ _ _ d D T E b R H ℓ p m hp hH hlo hhi hT he hE hR hm hmp hsig
  apply unweighted
  refine h D T E b R H ℓ p m _ hp hH hlo hhi hT (by simp) ?_ hE hR hm hmp
    (by simpa only [one_mul] using hsig)
  intro i _
  rw [sample,← map_mul,← map_mul,he]
  rfl

end Chowla.Freeze
end
end

-- Chowla.Freeze.Comap
/-! # Quantitatively bounded bases for inverse images

In the source and layer bases the preimage is the kernel of the
concatenated matrix, projected to its first coordinates. The projection
is an isomorphism, so its height estimate costs no further determinant.
-/

noncomputable section

noncomputable section
open Module OAI.Erdos3
open scoped Matrix Classical

namespace Chowla.Freeze
variable {ι κ τ L M : Type*} [Fintype ι] [Fintype κ] [Fintype τ]
  [AddCommGroup L] [Module ℚ L] [AddCommGroup M] [Module ℚ M]

private def firstEquiv (F : M →ₗ[ℚ] L) (V : Submodule ℚ L) :
    LinearMap.ker (F.coprod V.subtype) ≃ₗ[ℚ] V.comap F where
  toFun x := ⟨x.val.1, by
    have hx : F x.val.1 + x.val.2.val = 0 := LinearMap.mem_ker.mp x.property
    change F x.val.1 ∈ V
    rw [eq_neg_of_add_eq_zero_left hx]
    exact V.neg_mem x.val.2.property⟩
  invFun x := ⟨(x.val,⟨-F x.val,V.neg_mem x.property⟩), by
    apply LinearMap.mem_ker.mpr
    exact add_neg_cancel _⟩
  left_inv x := by
    have hx : F x.val.1 + x.val.2.val = 0 := LinearMap.mem_ker.mp x.property
    exact Subtype.ext (Prod.ext rfl (Subtype.ext (eq_neg_of_add_eq_zero_right hx).symm))
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem exists_kernel (b : Basis ι ℚ M) (e : Basis κ ℚ L) (T : M →ₗ[ℚ] L)
    {H : ℕ} (hH : 1 ≤ H) (hT : ∀ i j, RationalHeightLE (e.repr (T (b j)) i) H)
    {p : ℝ} (hp : 0 ≤ p) (hd : (Fintype.card κ : ℝ) ≤ p)
    (hHp : (H:ℝ) ≤ Real.exp p) :
    ∃ c : Basis (Fin (finrank ℚ (LinearMap.ker T))) ℚ (LinearMap.ker T), ∀ j i,
      (((b.repr (c j : M) i).num.natAbs):ℝ) ≤ Real.exp ((p+2)^7) ∧
      (((b.repr (c j : M) i).den):ℝ) ≤ Real.exp ((p+2)^7) := by
  let A := LinearMap.toMatrix b e T
  have he : LinearMap.ker A.mulVecLin = (LinearMap.ker T).comap b.equivFun.symm.toLinearMap := by
    ext x
    have hx : A *ᵥ x = e.equivFun (T (b.equivFun.symm x)) := by
      simpa only [← Basis.equivFun_apply, LinearEquiv.apply_symm_apply] using
        LinearMap.toMatrix_mulVec_repr b e T (b.equivFun.symm x)
    simp only [Submodule.mem_comap, LinearMap.mem_ker, Matrix.mulVecLin_apply]
    rw [hx]
    exact e.equivFun.map_eq_zero_iff
  let E := (LinearEquiv.ofEq _ _ he).trans (b.equivFun.symm.ofSubmodule' (LinearMap.ker T))
  obtain ⟨c,hc⟩ := exists_rational_kernel_basis_exp_height A hH
    (by simpa only [A,LinearMap.toMatrix_apply] using hT) hp hd hHp
  let σ := finCongr E.finrank_eq
  refine ⟨(c.map E).reindex σ,fun j i => ?_⟩
  have hv : b.repr (E (c (σ.symm j)) : M) i = (c (σ.symm j) : ι → ℚ) i := by
    change b.repr (b.equivFun.symm (c (σ.symm j) : ι → ℚ)) i = _
    rw [← Basis.equivFun_apply, LinearEquiv.apply_symm_apply]
  simp only [Basis.reindex_apply,Basis.map_apply,hv]
  exact hc _ _

theorem exists_comap_basis (F : M →ₗ[ℚ] L) (V : Submodule ℚ L) (b : Basis ι ℚ M)
    (e : Basis κ ℚ L) (a : Basis τ ℚ V)
    {H : ℕ} (hH : 1 ≤ H) (hb : ∀ i j, RationalHeightLE (e.repr (F (b j)) i) H)
    (ha : ∀ i j, RationalHeightLE (e.repr (a j : L) i) H)
    {p : ℝ} (hp : 0 ≤ p) (hd : (Fintype.card κ : ℝ) ≤ p)
    (hHp : (H:ℝ) ≤ Real.exp p) :
    ∃ c : Basis (Fin (finrank ℚ (V.comap F))) ℚ (V.comap F), ∀ j i,
      (((b.repr (c j : M) i).num.natAbs):ℝ) ≤ Real.exp ((p+2)^7) ∧
      (((b.repr (c j : M) i).den):ℝ) ≤ Real.exp ((p+2)^7) := by
  have hT : ∀ i j, RationalHeightLE
      (e.repr (F.coprod V.subtype ((b.prod a) j)) i) H := by
    intro i j
    change RationalHeightLE (e.repr (F ((b.prod a) j).1 + (((b.prod a) j).2 : L)) i) H
    cases j with
    | inl j =>
      rw [Basis.prod_apply_inl_fst,Basis.prod_apply_inl_snd,Submodule.coe_zero,add_zero]
      exact hb _ _
    | inr j =>
      rw [Basis.prod_apply_inr_fst,Basis.prod_apply_inr_snd,map_zero,zero_add]
      exact ha _ _
  obtain ⟨c,hc⟩ := exists_kernel (b.prod a) e (F.coprod V.subtype) hH hT hp hd hHp
  let E := firstEquiv F V
  let σ := finCongr E.finrank_eq
  refine ⟨(c.map E).reindex σ,fun j i => ?_⟩
  have hv := hc (σ.symm j) (.inl i)
  rw [Basis.prod_repr_inl] at hv
  simp only [Basis.reindex_apply,Basis.map_apply]
  exact hv

end Chowla.Freeze
end
end

-- Chowla.Freeze.Model
/-! # Controlled intrinsic geometry on any rational Lie subalgebra

Only the generators need bounded heights. Their number can be arbitrary.
The resulting model has the induced filtration and the full inverse image
of the ambient lattice. Its basis has bounded height in the original basis.
-/

noncomputable section

noncomputable section
open Module OAI.Erdos3

namespace Chowla.Freeze

variable {L ι : Type*} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}

theorem restricted_model (D : RationalFilteredNilmanifold L s d)
    (K : LieSubalgebra ℚ L) (v : ι → L)
    (hspan : Submodule.span ℚ (Set.range v) = K.toSubmodule)
    {p : ℝ} (hp : 0 ≤ p) (hD : D.GeometryComplexityLE p)
    (hv : ∀ i k, rationalLogHeight (D.basis.repr (v i) k) ≤ p) :
    ∃ E : RationalFilteredNilmanifold K s (finrank ℚ K),
      E.filtration = D.filtration.restrictLieSubalgebra K ∧
      E.lattice = D.lattice.comap (NilpotentLieBCHGroup.map
        (hnil := (D.filtration.restrictLieSubalgebra K).lowerCentralSeries_eq_bot)
        K.incl) ∧
      E.GeometryComplexityLE ((p+3)^11) ∧
      ∀ i k, rationalLogHeight (D.basis.repr (E.basis i : L) k) ≤ p+1 := by
  classical
  let u : ι → K := fun i => ⟨v i, show v i ∈ K.toSubmodule by
    rw [← hspan]
    exact Submodule.subset_span (Set.mem_range_self i)⟩
  have hu : Submodule.span ℚ (Set.range u) = ⊤ := by
    apply Submodule.map_injective_of_injective K.toSubmodule.subtype_injective
    rw [Submodule.map_span,Submodule.map_top,Submodule.range_subtype,← Set.range_comp]
    exact hspan
  let H := ⌈Real.exp p⌉₊
  have hH : 1 ≤ H := one_le_ceil_exp p
  have hHp : (H:ℝ) ≤ Real.exp (p+1) := ceil_exp_le_exp_add_one hp
  have hpp : p ≤ p+1 := le_add_of_nonneg_right zero_le_one
  have hp1 := hp.trans hpp
  have hd : (Fintype.card (Fin d):ℝ) ≤ p+1 := by
    simpa only [Fintype.card_fin] using hD.1.trans hpp
  obtain ⟨b,N,hN,hNg,hb,hc,hin,hout⟩ :=
    exists_subalgebra_basis_and_grid D.basis K u hu D.lattice hH D.grid_pos
      (fun i k => rationalHeightLE_ceil_exp (hv i k))
      (fun i j k => rationalHeightLE_ceil_exp (hD.2.2.1 i j k))
      D.inner_grid D.outer_grid hp1 hd hHp (hD.2.1.trans (Real.exp_le_exp.mpr hpp))
  let F := D.filtration.restrictLieSubalgebra K
  have hlayer (i : Fin (s+1)) :
      ∃ c : Basis (Fin (finrank ℚ (F.layer (i.val+1)))) ℚ (F.layer (i.val+1)),
        ∀ j k, rationalLogHeight (b.repr (c j : K) k) ≤ (p+1+2)^7 := by
    obtain ⟨c,hh⟩ := exists_comap_basis K.incl.toLinearMap (D.filtration.layer (i.val+1))
      b D.basis (D.layerBasis i) hH (fun k j => hb j k)
      (fun k j => rationalHeightLE_ceil_exp (hD.2.2.2 i j k)) hp1 hd hHp
    exact ⟨c, fun j k => (rationalLogHeight_le_iff _ _).mpr (hh j k)⟩
  choose c hc' using hlayer
  let E : RationalFilteredNilmanifold K s (finrank ℚ K) :=
    { filtration := F
      basis := b
      layerBasis := c
      lattice := D.lattice.comap
        (NilpotentLieBCHGroup.map (hnil := F.lowerCentralSeries_eq_bot) K.incl)
      grid := N
      grid_pos := hN
      inner_grid := hin
      outer_grid := hout }
  have h3 : 1 ≤ p+1+2 := by linarith
  have hbound : p+1 ≤ (p+1+2)^11 :=
    le_trans (by linarith : p+1 ≤ p+1+2) (le_self_pow₀ h3 (by decide))
  have h9 : (p+1+2)^9 ≤ (p+1+2)^11 := pow_le_pow_right₀ h3 (by decide)
  have h7 : (p+1+2)^7 ≤ (p+1+2)^11 := pow_le_pow_right₀ h3 (by decide)
  rw [show p+3 = p+1+2 by linarith]
  exact ⟨E,rfl,rfl,
    ⟨(Nat.cast_le.mpr (lie_subalgebra_finrank_le D.basis K)).trans (hd.trans hbound),
      hNg.trans (Real.exp_le_exp.mpr h9),
      fun i j k => (rationalLogHeight_le_iff _ _).mpr (hc i j k),
      fun i j k => (hc' i j k).trans h7⟩,
    fun i k => rationalLogHeight_le_of_height (hb i k) hHp⟩

end Chowla.Freeze
end
end

-- Chowla.Tuning.Isolate
noncomputable section
open Finset Filter
open scoped ComplexConjugate
namespace Chowla.Tuning
open PrimeTwist.Spectrum

lemma osc_add_time (x y a : ℝ) : osc (x+y) a = osc x a * osc y a := by
  rw [osc,osc,osc,← Complex.exp_add]
  push_cast
  ring_nf

lemma osc_half {a : ℝ} (ha : a ≠ 0) : osc (Real.pi/a) a = -1 := by
  rw [osc,mul_div_cancel₀ Real.pi ha,mul_comm,Complex.exp_pi_mul_I]

variable {ι : Type*}

theorem isolate (s : Finset ι) (w : ι → ℝ) (hw : ∀ i ∈ s, w i ≠ 0) :
    ∃ T : ℝ, 0 ≤ T ∧ ∀ (c : ι → ℂ) (z : ℂ) (M : ℝ),
      (∀ t : ℝ, |t| ≤ T → ‖z + ∑ i ∈ s, c i * osc t (w i)‖ ≤ M) → ‖z‖ ≤ M := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨0,le_rfl,fun _ _ _ h => by simpa using h 0 (by simp)⟩
  | @insert j s hj ih =>
    obtain ⟨T,hT,h⟩ := ih (fun i hi => hw i (mem_insert_of_mem hi))
    let a := Real.pi / w j
    have ha : osc a (w j) = -1 := osc_half (hw j (mem_insert_self ..))
    refine ⟨T+|a|,by positivity,fun c z M hb => ?_⟩
    let f := fun t => z + ∑ i ∈ insert j s, c i * osc t (w i)
    apply h (fun i => c i * ((1 + osc a (w i))/2)) z M
    intro t ht
    have e : z + ∑ i ∈ s, c i * ((1 + osc a (w i))/2) * osc t (w i) =
        (f t + f (t+a))/2 := by
      simp only [f, sum_insert hj,osc_add_time,ha]
      rw [show (∑ i ∈ s, c i * ((1 + osc a (w i))/2) * osc t (w i)) =
          ((∑ i ∈ s, c i * osc t (w i)) +
          ∑ i ∈ s, c i * (osc t (w i) * osc a (w i)))/2 by
        rw [← sum_add_distrib,sum_div]
        exact sum_congr rfl fun _ _ => by ring]
      ring
    rw [e,norm_div,Complex.norm_ofNat,div_le_iff₀ (by norm_num : (0:ℝ) < 2)]
    exact (norm_add_le _ _).trans ((add_le_add (hb t (by linarith [abs_nonneg a]))
      (hb (t+a) ((abs_add_le ..).trans (by linarith)))).trans_eq (by ring))

theorem coefficient (s : Finset ι) (w : ι → ℝ) (hw : Function.Injective w) :
    ∀ᶠ T : ℝ in atTop, ∀ i ∈ s, ∀ (c : ι → ℂ) (M : ℝ),
      (∀ t : ℝ, |t| ≤ T → ‖∑ j ∈ s, c j * osc t (w j)‖ ≤ M) → ‖c i‖ ≤ M := by
  classical
  refine s.eventually_all.mpr fun i hi => ?_
  obtain ⟨T,_,h⟩ := isolate (s.erase i) (fun j => w j - w i)
    fun j hj => sub_ne_zero.mpr (hw.ne (mem_erase.mp hj).1)
  filter_upwards [eventually_ge_atTop T] with B hb c M hm
  apply h c _ M
  intro t ht
  have e : c i + ∑ j ∈ s.erase i, c j * osc t (w j - w i) =
      (∑ j ∈ s, c j * osc t (w j)) * conj (osc t (w i)) := by
    rw [sum_mul,← add_sum_erase _ _ hi]
    refine congrArg₂ (· + ·) ?_ ?_
    · rw [mul_assoc,Complex.mul_conj,Complex.normSq_eq_norm_sq,norm_osc]
      simp
    exact sum_congr rfl fun j _ => by rw [osc_sub, mul_assoc]
  rw [e,norm_mul,Complex.norm_conj,norm_osc,mul_one]
  exact hm t (ht.trans hb)

end Chowla.Tuning
end

-- Chowla.Tuning.Spectrum
noncomputable section
open Finset Real
namespace Chowla.Tuning
open PrimeTwist.Spectrum

variable {P : Finset ℕ}

def integer (v : ↥P → ℕ) := ∏ p : P, p.val ^ v p

lemma integer_pos (hp : ∀ p ∈ P, Nat.Prime p) (v : ↥P → ℕ) :
    0 < integer v :=
  prod_pos fun p _ => pow_pos (hp _ p.property).pos _

lemma integer_read (hp : ∀ p ∈ P, Nat.Prime p) (v : ↥P → ℕ) (q : P) :
    (integer v).factorization q = v q := by
  unfold integer
  rw [Nat.factorization_prod_apply (fun p _ => pow_ne_zero _ (hp _ p.property).ne_zero),
    sum_eq_single_of_mem q (mem_univ q)]
  · simp [(hp _ q.property).factorization_pow]
  intro p _ hn
  rw [(hp _ p.property).factorization_pow,Finsupp.single_eq_of_ne]
  exact fun he => hn (Subtype.ext he.symm)

def frequency (v : ↥P → ℕ) := Real.log (integer v)

theorem frequency_inj (hp : ∀ p ∈ P, Nat.Prime p) :
    Function.Injective (frequency (P := P)) := by
  intro v w h
  have hv : 0 < (integer v:ℝ) := by exact_mod_cast integer_pos hp v
  have hw : 0 < (integer w:ℝ) := by exact_mod_cast integer_pos hp w
  have e : integer v = integer w := by
    exact_mod_cast Real.log_injOn_pos hv hw h
  funext q
  rw [← integer_read hp v q, e, integer_read hp]

lemma frequency_eq (hp : ∀ p ∈ P, Nat.Prime p) (v : ↥P → ℕ) :
    frequency v = ∑ p : P, (v p:ℝ) * Real.log p.val := by
  rw [frequency,integer,Nat.cast_prod, Real.log_prod
    (fun p _ => Nat.cast_ne_zero.mpr (pow_ne_zero _ (hp _ p.property).ne_zero))]
  simp_rw [Nat.cast_pow, Real.log_pow]

lemma osc_pow (t x : ℝ) (n : ℕ) : osc t ((n:ℝ)*x) = osc t x ^ n := by
  induction n with
  | zero => simp [osc]
  | succ n ih => rw [Nat.cast_succ,add_mul,one_mul,osc_add,ih,pow_succ]

lemma osc_sum {ι : Type*} (s : Finset ι) (t : ℝ) (f : ι → ℝ) :
    osc t (∑ i ∈ s, f i) = ∏ i ∈ s, osc t (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [osc]
  | @insert a s ha ih => rw [sum_insert ha, prod_insert ha, osc_add, ih]

def indices (P : Finset ℕ) (k : ℕ) : Finset (↥P → ℕ) :=
  Fintype.piFinset fun _ => range (k+1)

lemma indices_card (P : Finset ℕ) (k : ℕ) : (indices P k).card = (k+1)^P.card := by
  simp [indices,Fintype.card_piFinset]

def coeff (z : ℕ → ℂ) (k : ℕ) (v : ↥P → ℕ) : ℂ :=
  ∏ p : P, z p ^ (k-v p) * (k.choose (v p):ℂ)

def amplitude (P : Finset ℕ) (z : ℕ → ℂ) (k : ℕ) (t : ℝ) :=
  ∏ p : P, (osc t (Real.log p.val) + z p)^k

theorem expand (hp : ∀ p ∈ P, Nat.Prime p) (z : ℕ → ℂ) (k : ℕ) (t : ℝ) :
    amplitude P z k t = ∑ v ∈ indices P k, coeff z k v * osc t (frequency v) := by
  simp only [amplitude,add_pow,prod_univ_sum,indices]
  apply sum_congr rfl
  intro v _
  rw [frequency_eq hp, osc_sum, coeff,← prod_mul_distrib]
  exact prod_congr rfl fun p _ => by rw [osc_pow]; ring

lemma coeff_mass (hp : ∀ p ∈ P, Nat.Prime p) (z : ℕ → ℂ) (hz : ∀ p ∈ P, ‖z p‖ = 1)
    (k : ℕ) : ((2:ℝ)^k)^P.card ≤ ∑ v ∈ indices P k, ‖coeff z k v‖ := by
  have h := norm_sum_le (indices P k) (fun v => coeff (fun _ => 1) k v * osc 0 (frequency v))
  rw [← expand hp (fun _ => 1)] at h
  have he : ‖amplitude P (fun _ => 1) k 0‖ = ((2:ℝ)^k)^P.card := by
    simp [amplitude,osc,one_add_one_eq_two]
  rw [he] at h
  refine h.trans_eq (sum_congr rfl fun v _ => ?_)
  rw [norm_mul,norm_osc,mul_one,coeff,coeff,norm_prod,norm_prod]
  exact prod_congr rfl fun p _ => by simp only [norm_mul,norm_pow,hz _ p.property,norm_one]

end Chowla.Tuning
end

-- Chowla.Tuning.Uniform
noncomputable section
open Finset Filter
open scoped Topology
namespace Chowla.Tuning
open PrimeTwist.Spectrum

private lemma choose_power (d : ℕ) {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) :
    ∃ k : ℕ, ((k:ℝ)+1)^d * r^k < 1 := by
  have h := (tendsto_pow_const_mul_const_pow_of_lt_one d hr hr').const_mul ((2:ℝ)^d)
  rw [mul_zero] at h
  obtain ⟨k,hk,hk'⟩ := ((eventually_ge_atTop 1).and (h.eventually (gt_mem_nhds zero_lt_one))).exists
  refine ⟨k,lt_of_le_of_lt ?_ hk'⟩
  have hx : 1 ≤ (k:ℝ) := by exact_mod_cast hk
  rw [← mul_assoc,← mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by linarith) d) (by positivity)

private lemma miss {x y : ℂ} {δ : ℝ} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (hd : 0 < δ) (hd' : δ ≤ 1) (h : δ ≤ ‖x-y‖) : ‖x+y‖ ≤ (1-δ^2/8)*2 := by
  have e := parallelogram_law_with_norm ℂ x y
  rw [hx,hy] at e
  have ht : 0 ≤ 1-δ^2/8 := by nlinarith
  have he : ‖x+y‖^2 ≤ ((1-δ^2/8)*2)^2 := by
    nlinarith only [e,pow_le_pow_left₀ hd.le h 2,sq_nonneg (δ^2)]
  nlinarith only [he,ht,norm_nonneg (x+y)]

private lemma small_amplitude {P : Finset ℕ} {z : ℕ → ℂ} {δ : ℝ}
    (hz : ∀ p ∈ P, ‖z p‖ = 1) (hd : 0 < δ) (hd' : δ ≤ 1) (k : ℕ) (t : ℝ)
    (h : ∃ p ∈ P, δ ≤ ‖osc t (Real.log p) - z p‖) :
    ‖amplitude P z k t‖ ≤ (1-δ^2/8)^k * ((2:ℝ)^k)^P.card := by
  obtain ⟨p,hp,he⟩ := h
  let q : P := ⟨p,hp⟩
  have hr : 0 ≤ 1-δ^2/8 := by nlinarith
  rw [amplitude,norm_prod, ← mul_prod_erase _ _ (mem_univ q)]
  have hb : ((2:ℝ)^k)^P.card = ∏ _ : P, (2:ℝ)^k := by simp
  rw [hb, ← mul_prod_erase _ (fun _ => (2:ℝ)^k) (mem_univ q), ← mul_assoc]
  apply mul_le_mul _ _ (by positivity) (by positivity)
  · rw [norm_pow, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (miss (norm_osc ..) (hz _ hp) hd hd' he) k
  refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => ?_
  rw [norm_pow]
  exact pow_le_pow_left₀ (by positivity) ((norm_add_le ..).trans (by rw [norm_osc,hz _ i.property]; norm_num)) _

theorem uniform {P : Finset ℕ} (hp : ∀ p ∈ P, Nat.Prime p)
    {δ : ℝ} (hd : 0 < δ) (hd' : δ ≤ 1) :
    ∃ T : ℝ, 0 ≤ T ∧ ∀ z : ℕ → ℂ, (∀ p ∈ P, ‖z p‖ = 1) →
      ∃ t : ℝ, |t| ≤ T ∧ ∀ p ∈ P, ‖osc t (Real.log p) - z p‖ < δ := by
  let r := 1-δ^2/8
  have hr : 0 ≤ r := by dsimp [r]; nlinarith
  have hr' : r < 1 := by dsimp [r]; nlinarith
  obtain ⟨k,hk⟩ := choose_power P.card hr hr'
  obtain ⟨T,hT,h⟩ := ((eventually_ge_atTop 0).and
    (coefficient (indices P k) frequency (frequency_inj hp))).exists
  refine ⟨T,hT,fun z hz => ?_⟩
  by_contra! hw
  let B := ((2:ℝ)^k)^P.card
  have hb (t : ℝ) (ht : |t| ≤ T) :
      ‖∑ v ∈ indices P k, coeff z k v * osc t (frequency v)‖ ≤ r^k * B := by
    rw [← expand hp]
    exact small_amplitude hz hd hd' k t (hw t ht)
  have hh : B ≤ ∑ _ ∈ indices P k, r^k * B :=
    (coeff_mass hp z hz k).trans (sum_le_sum fun i hi => h i hi (coeff z k) _ hb)
  rw [sum_const,indices_card,nsmul_eq_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_one,← mul_assoc] at hh
  exact (not_lt_of_ge hh) (mul_lt_of_lt_one_left (by dsimp [B]; positivity) hk)

end Chowla.Tuning
end

-- Chowla.Tuning.Correction
noncomputable section
open Finset
namespace Chowla.Tuning
open PrimeTwist.Spectrum

def base (t : ℝ) (n : ℕ) : ℂ := osc t (Real.log n)

@[simp] theorem norm_base (t : ℝ) (n : ℕ) : ‖base t n‖ = 1 := norm_osc ..

def correction (P : Finset ℕ) (r : ℕ → ℂ) (n : ℕ) : ℂ :=
  ∏ p ∈ P, (r p)^n.factorization p

def tuned (P : Finset ℕ) (z : ℕ → ℂ) (t : ℝ) (n : ℕ) : ℂ :=
  base t n * correction P (fun p => z p / base t p) n

variable {P : Finset ℕ} {r z : ℕ → ℂ} {p n : ℕ} {t δ : ℝ}

theorem correction_unit (hr : ∀ p ∈ P, ‖r p‖ = 1) (n : ℕ) :
    ‖correction P r n‖ = 1 := by
  rw [correction,norm_prod]
  exact prod_eq_one fun i hi => by rw [norm_pow,hr i hi,one_pow]

theorem tuned_unit (hz : ∀ p ∈ P, ‖z p‖ = 1) (t : ℝ) (n : ℕ) :
    ‖tuned P z t n‖ = 1 := by
  rw [tuned,norm_mul,norm_base,one_mul]
  exact correction_unit (fun p hp => by simp [hz p hp]) n

theorem correction_prime (hp : p.Prime) (h : p ∈ P) (hn : 0 < n) (r : ℕ → ℂ) :
    correction P r (p*n) = r p * correction P r n := by
  simp only [correction, Nat.factorization_mul hp.ne_zero hn.ne',Finsupp.add_apply,pow_add,
    prod_mul_distrib]
  congr 1
  rw [prod_eq_single_of_mem p h]
  · simp [hp.factorization_self]
  intro q _ hnq
  rw [hp.factorization,Finsupp.single_eq_of_ne hnq,pow_zero]

theorem tuned_prime (hp : p.Prime) (h : p ∈ P) (hn : 0 < n) (z : ℕ → ℂ) (t : ℝ) :
    tuned P z t (p*n) = z p * tuned P z t n := by
  have he : base t (p*n) = base t p * base t n := by
    rw [base, Nat.cast_mul,Real.log_mul (Nat.cast_ne_zero.mpr hp.ne_zero)
      (Nat.cast_ne_zero.mpr hn.ne'),osc_add]
    rfl
  have h₀ : base t p ≠ 0 := norm_ne_zero_iff.mp (by simp)
  rw [tuned,he,correction_prime hp h hn,tuned]
  field_simp

lemma mul_unit_diff {x y : ℂ} (hx : ‖x‖ = 1) :
    ‖x*y-1‖ ≤ ‖x-1‖ + ‖y-1‖ := by
  have h := dist_triangle (x*y) x 1
  simp only [dist_eq_norm] at h
  refine h.trans ?_
  rw [show x*y-x = x*(y-1) by ring, norm_mul,hx,one_mul,add_comm]

lemma pow_unit_diff {x : ℂ} (hx : ‖x‖ = 1) (n : ℕ) :
    ‖x^n-1‖ ≤ n*‖x-1‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',Nat.cast_succ,add_mul,one_mul,add_comm]
    exact (mul_unit_diff hx).trans (add_le_add le_rfl ih)

lemma correction_diff (hr : ∀ p ∈ P, ‖r p‖ = 1) (he : ∀ p ∈ P, ‖r p - 1‖ ≤ δ)
    (n : ℕ) : ‖correction P r n - 1‖ ≤ ∑ p ∈ P, (n.factorization p:ℝ)*δ := by
  induction P using Finset.induction_on with
  | empty => simp [correction]
  | @insert p P hp ih =>
    have hu := hr p (mem_insert_self ..)
    rw [sum_insert hp,correction,prod_insert hp]
    apply (mul_unit_diff (by rw [norm_pow,hu,one_pow])).trans
    exact add_le_add ((pow_unit_diff hu _).trans
      (mul_le_mul_of_nonneg_left (he _ (mem_insert_self ..)) (Nat.cast_nonneg _)))
      (ih (fun _ h => hr _ (mem_insert_of_mem h)) (fun _ h => he _ (mem_insert_of_mem h)))

theorem total_valuation (hp : p.Prime) (M : ℕ) :
    ∑ n ∈ Ioc 0 M, (n.factorization p:ℝ) ≤ M := by
  have hs : Ioc 0 M = Ico 1 (M+1) := by ext; simp; omega
  have h := (Nat.factorization_factorial_le_div_pred hp M).trans (Nat.div_le_self ..)
  rw [← Finset.prod_Ico_id_eq_factorial,
    Nat.factorization_prod_apply (fun n hn => Nat.ne_of_gt (mem_Ico.mp hn).1)] at h
  rw [hs]
  exact_mod_cast h

theorem tuned_total (hp : ∀ p ∈ P, Nat.Prime p) (hz : ∀ p ∈ P, ‖z p‖ = 1)
    (hd : 0 ≤ δ) (he : ∀ p ∈ P, ‖base t p - z p‖ ≤ δ) (M : ℕ) :
    ∑ n ∈ Ioc 0 M, ‖tuned P z t n - base t n‖ ≤ P.card * ((M:ℝ)*δ) := by
  let r := fun p => z p / base t p
  have hr (p) (h : p ∈ P) : ‖r p‖ = 1 := by simp [r,hz p h]
  have hv (p) (h : p ∈ P) : ‖r p - 1‖ ≤ δ := by
    have hn : base t p ≠ 0 := norm_ne_zero_iff.mp (by simp)
    rw [show r p = _ from rfl,div_sub_one hn,norm_div,norm_base,div_one,norm_sub_rev]
    exact he p h
  refine (sum_le_sum (s := Ioc 0 M) (g := fun n => ∑ p ∈ P, (n.factorization p:ℝ)*δ)
    (fun n _ => ?_)).trans ?_
  · change ‖base t n * correction P r n - base t n‖ ≤ _
    rw [show base t n * correction P r n - base t n = base t n * (correction P r n-1) by ring,
      norm_mul,norm_base,one_mul]
    exact correction_diff hr hv n
  rw [sum_comm]
  refine (sum_le_sum (g := fun _ => (M:ℝ)*δ) fun p hh => ?_).trans_eq (by simp)
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right (total_valuation (hp p hh) M) hd

end Chowla.Tuning
end
